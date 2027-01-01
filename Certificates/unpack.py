#!/usr/bin/env python3
"""Unpack the data files of the certificates and compare everything with the manifest.

    python3 Certificates/unpack.py                  fetch the archives, unpack all data files, then check all files
    python3 Certificates/unpack.py --from FOLDER    the same with archives that lie in FOLDER
    python3 Certificates/unpack.py --check          only check the files against Certificates/MANIFEST.sha256
    python3 Certificates/unpack.py --clean          remove the unpacked data files again (the archives stay)

The numbers of the certificates are files `<name>.bin`, and Lean needs each of them next to the module that reads
it. A part of them is stored in this repository in compressed form, as `<name>.bin.xz`. The others are stored in
archives, the files of the release `certificates` of this repository: `Trees-<number>.tar.xz` holds the files
`Trees/H<number>*.bin`, and `Tubes.tar.xz` the files `Valley/G*.bin`. The program looks for the archives in the folder
`Certificates/archives` (or in FOLDER). Archives that are not there are downloaded into this folder by the GitHub
command line program: `gh release download certificates`. Without `gh`, download the files of the release in a browser
and put them into this folder. No archive is needed if its data files are already unpacked.

`ARCHIVES.sha256` lists the SHA-256 of every archive, and `MANIFEST.sha256` the SHA-256 of every Lean module and of
every data file below `Certificates/` (of a data file in its unpacked form), both in the format of `sha256sum`. An
archive that differs from its digest is not unpacked, and no data file is written that differs from the manifest.
The program needs Python 3.8 or later with its standard library only. The option `--jobs N` sets the number of
processes (default: all cores).
"""
import argparse
import hashlib
import lzma
import os
import re
import shutil
import subprocess
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
MANIFEST = os.path.join(ROOT, "MANIFEST.sha256")
ARCHIVES = os.path.join(ROOT, "ARCHIVES.sha256")
RELEASE = "certificates"


def read_digests(path):
    entries = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if line:
                digest, name = line.split("  ", 1)
                entries[name] = digest
    return entries


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def own_files(name):
    """The pattern of the data files that an archive holds."""
    tree = re.fullmatch(r"Trees-(\d+)\.tar\.xz", name)
    return re.compile(rf"Trees/H{tree[1]}(?!\d)\w*\.bin" if tree else {"Tubes.tar.xz": r"Valley/G\d\w*\.bin"}[name])


def write(rel, data, digest):
    """Write a data file if its contents have the digest of the manifest."""
    if hashlib.sha256(data).hexdigest() != digest:
        return rel, "MISMATCH"
    target = os.path.join(ROOT, *rel.split("/"))
    with open(target + ".part", "wb") as f:
        f.write(data)
    os.replace(target + ".part", target)
    return rel, "unpacked"


def unpack_one(job):
    """Write the data file of one `.bin.xz` file unless it is there with the digest of the manifest."""
    rel, digest = job
    target = os.path.join(ROOT, rel)
    if os.path.exists(target) and sha256_of(target) == digest:
        return [(rel, "kept")]
    with lzma.open(target + ".xz", "rb") as f:
        return [write(rel, f.read(), digest)]


def unpack_archive(job):
    """Write the data files of one archive: `wanted` gives the digest of each of them."""
    path, wanted = job
    out = []
    with tarfile.open(path, "r|xz") as archive:
        for member in archive:
            if not member.isfile() or member.name not in wanted:
                return out + [(f"{os.path.basename(path)}: {member.name!r}", "UNEXPECTED")]
            out.append(write(member.name, archive.extractfile(member).read(), wanted[member.name]))
    return out


def check_one(job):
    rel, digest = job
    target = os.path.join(ROOT, rel)
    if not os.path.exists(target):
        return rel, "MISSING"
    return rel, "ok" if sha256_of(target) == digest else "MISMATCH"


def check_archive(job):
    path, digest = job
    if not os.path.exists(path):
        return os.path.basename(path), "MISSING"
    return os.path.basename(path), "ok" if sha256_of(path) == digest else "MISMATCH"


def download(names, folder, repo):
    """Download the missing archives of the release with `gh`; the result is a message if this fails."""
    if shutil.which("gh") is None:
        return "the program `gh` was not found"
    os.makedirs(folder, exist_ok=True)
    command = ["gh", "release", "download", RELEASE, "--dir", folder, "--skip-existing"]
    if repo:
        command += ["--repo", repo]
    for name in names:
        command += ["--pattern", name]
    print(f"downloading {len(names)} archives of the release `{RELEASE}` into {folder}", flush=True)
    done = subprocess.run(command, cwd=ROOT)
    return None if done.returncode == 0 else f"`gh release download {RELEASE}` ended with exit code {done.returncode}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--from", dest="folder", default=os.path.join(ROOT, "archives"),
                    help="folder of the archives (default: Certificates/archives)")
    ap.add_argument("--repo", help="repository of the release as OWNER/NAME (default: the origin of this clone)")
    ap.add_argument("--check", action="store_true", help="only compare the files with the manifest")
    ap.add_argument("--clean", action="store_true", help="remove the unpacked data files")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = ap.parse_args()
    folder = os.path.abspath(args.folder)

    manifest = read_digests(MANIFEST)
    data = sorted(rel for rel in manifest if rel.endswith(".bin"))
    packed = [rel for rel in data if os.path.exists(os.path.join(ROOT, rel + ".xz"))]

    if args.clean:
        removed = 0
        for rel in data:
            target = os.path.join(ROOT, rel)
            if os.path.exists(target):
                os.remove(target)
                removed += 1
        print(f"removed {removed} unpacked data files")
        return 0

    archives = read_digests(ARCHIVES)
    contents = {name: {rel: manifest[rel] for rel in data if own_files(name).fullmatch(rel)} for name in archives}

    bad = []
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        if not args.check:
            there = {rel for rel, state in pool.map(
                check_one, [item for files in contents.values() for item in files.items()], chunksize=8) if state == "ok"}
            needed = [name for name, files in contents.items() if not files.keys() <= there]
            missing = [name for name in needed if not os.path.exists(os.path.join(folder, name))]
            trouble = download(missing, folder, args.repo) if missing else None
            wrong = [(name, state) for name, state in pool.map(
                check_archive, [(os.path.join(folder, name), archives[name]) for name in needed]) if state != "ok"]
            if wrong:
                if trouble:
                    print(trouble, file=sys.stderr)
                for name, state in wrong:
                    print(f"  {state}: {name}", file=sys.stderr)
                print(f"STOPPED, nothing was changed: {len(wrong)} archives in {folder} are missing or differ from "
                      f"Certificates/ARCHIVES.sha256. They are the files of the release `{RELEASE}` of this repository.",
                      file=sys.stderr)
                return 1
            print(f"archives: {len(archives)}, of which {len(needed)} are needed; their digests are those of ARCHIVES.sha256")
            counts = {"kept": sum(len(contents[name]) for name in archives if name not in needed)}
            jobs = [pool.submit(unpack_archive, (os.path.join(folder, name), contents[name])) for name in needed]
            jobs += [pool.submit(unpack_one, (rel, manifest[rel])) for rel in packed]
            for job in jobs:
                for rel, state in job.result():
                    counts[state] = counts.get(state, 0) + 1
                    if state not in ("kept", "unpacked"):
                        bad.append((rel, state))
            print("data files: " + ", ".join(f"{v} {k}" for k, v in sorted(counts.items()) if v))
        ok = 0
        for rel, state in pool.map(check_one, sorted(manifest.items()), chunksize=8):
            if state == "ok":
                ok += 1
            else:
                bad.append((rel, state))
    print(f"files of the manifest: {len(manifest)}; with the digest of the manifest: {ok}")
    for rel, state in bad[:20]:
        print(f"  {state}: {rel}", file=sys.stderr)
    if bad:
        print(f"FAILED: {len(bad)} files are missing or differ from the manifest", file=sys.stderr)
        return 1
    print("all files agree with the manifest")
    return 0


if __name__ == "__main__":
    sys.exit(main())
