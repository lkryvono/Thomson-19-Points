# Certificates

The computational part of the proof consists of the statements of the table below; they are stated
in [AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), in the
sections that the table names. Each of them is established by certificates: exact data on which
the Lean kernel evaluates a checker. The checkers and the theorems that derive a mathematical
statement from an accepted check are in [LeanCode](../LeanCode). This folder holds the data:
5,029 Lean modules with 4,592 binary files.

| Folder | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| [Candidate](Candidate) | The configuration $X$ of the theorem: the critical point of the family with nine parameters, the 100 decimal places of its parameters and of its energy, and its symmetry group (Section 4) | 14 | `N19.S06_proof` |
| [Separation](Separation) | Two marked points: the inner products of a minimizer are at most $0.7855$, so that any two points have a distance of more than $0.655$ (Section 5) | 7 | `N19.Two.s07` |
| [Height](Height) | Every supporting plane of the convex hull has a distance of more than $0.74$ from the centre, in two steps (Section 5) | 9 | `N19.Two.s10`, `N19.Two.s19` |
| [Contacts](Contacts) | Two points at a distance of at most $1.075$ are joined by an edge of the convex hull (Section 6) | 9 | `N19.Two.s11` |
| [Faces](Faces) | Every cycle of three edges bounds a triangle of the hull, and every vertex has at least four neighbours (Section 6) | 11 | `N19.Pole.s15` |
| [Functions](Functions) | Tables with 50 nodes of the functions of a triangle that all energy bounds use: they are bounds at the nodes and between them (Section 7) | 34 | `N19.Tab.cert`, `N19.Tab.small` |
| [Degree](Degree) | Energy bounds for all triangulations with a vertex of degree $8,\ldots,18$, with 19 choices of the multipliers (Section 8) | 20 | `N19.Deg.deg_le` |
| [Census](Census) | The enumeration of the triangulations with a vertex of degree four (`D4`) and of those with degrees at least five (`D5`): 590,852 lists of steps (Section 9) | 49 | `N19.Census.D4.complete`, `N19.Census.D5.complete` |
| [Table](Table) | The table with 2,198 entries, and its evaluation for all lists of the census: all but 4,324 are excluded (Section 10) | 33 | `N19.Table.A.excl` |
| [Trees](Trees) | The remaining 1,791 triangulations: one certificate for 1,648 of them (`Q…`), trees with a few certificates for 109 (`S…`), small trees for 20 (`F…`), and 14 large trees (`H…`, named after the number of the triangulation), nine of which use the tubes; 157,459 certificates in all (Section 11) | 4,202 | `N19.Tree.H101150.treat` and the same theorem for the other triangulations |
| [Balls](Balls) | The neighbourhood of $X$: a global minimizer in one of the two balls `V0`, `V1` is congruent to $X$. These balls are divided into slabs across the valley of the energy. A third ball `W80` around another configuration contains no minimizer; the trees `H101150` and `H229297` use it (Section 12) | 40 | `N19.Slab.dones` |
| [Valley](Valley) | The tubes around five configurations of the valley: a global minimizer in one of them is congruent to $X$. The fifteen neighbourhoods `A0` to `D11` have certificates of degree four; 35 more, with the names `G…`, belong to 29 further configurations with small energy, whose tubes are used by the large trees; `G62016` is a larger neighbourhood of the centre of `D6` (Section 13) | 587 | `N19.Quartic.tubes` |
| [Paths](Paths) | The lists of the census that the table leaves: every one belongs to a triangulation of the folder `Trees` (Section 11) | 13 | `N19.Left.D4.all`, `N19.Left.D5.all` |
| [Theorem](Theorem) | The theorem in the form of the proof | 1 | `N19.unique`, `N19.thm19` |

A *triangulation* is a triangulation of the sphere with 19 vertices, 51 edges and 34 triangles; the
convex hull of a global minimizer, with its faces cut into triangles, gives one. A *list of steps* describes how the
triangulation is built up around its vertices, one after the other. A *box* prescribes a range for the
length of each of the 51 edges, and a *tree* divides the box of all lengths into boxes with one
certificate each.

## Data and modules

The numbers are stored in binary files, and a module reads them by elaborators of the library
[CAPNumeral](../LeanCode/CAPNumeral): the term `nat% "D11.bin" 3` in [Valley/D11.lean](Valley/D11.lean)
is the natural number with the index 3, counted from 0, of the file `D11.bin`, which lies next to the module, and `ce%`, `hd%`, `mx%` and `tr%` give lists of numbers of
certain forms. The elaborators only produce literals. The Lean kernel sees the same terms as if the numbers were
written in the module, and it checks every statement about them; so nothing has to be trusted about the
files or the elaborators.

A theorem about the data has the form `check data = true := by decide +kernel`: the kernel evaluates the
checker. The other theorems of a module apply the soundness theorem of the checker. Almost all modules were
written by programs. The header of a module often names its program; the programs are not part of
this repository, and nothing in the verification depends on them: Lean checks the modules as they are.
The files to read are [Theorem/Thomson19.lean](Theorem/Thomson19.lean), [Paths/D4.lean](Paths/D4.lean),
[Valley/Valley.lean](Valley/Valley.lean) and the files `Main.lean` of the folders.

Every Lean file below this folder is a module of the Lake library `Certificates`; the module `Certificates.Census.D4.B000` is the file [Census/D4/B000.lean](Census/D4/B000.lean).

## Unpacking

The binary files are stored compressed, and Lean needs them unpacked. The data of nine large trees and of the tubes `G…` are
stored in ten archives (634 MB), the files of the release `certificates` of this repository: `Trees-<number>.tar.xz` holds
the files `Trees/H<number>….bin`, and `Tubes.tar.xz` the files `Valley/G….bin`. All others are stored in this
folder, as `<name>.bin.xz` (77 MB). From the root of the repository:

```sh
python3 Certificates/unpack.py
```

The program looks for the archives in the folder `Certificates/archives`. It downloads those that are not there with the
GitHub command line program (`gh release download certificates`, after `gh auth login`). Without `gh`, download the files of
the release in a browser and put them into this folder, or into another folder that is then named with `--from FOLDER`.
An archive that differs from its SHA-256 in [ARCHIVES.sha256](ARCHIVES.sha256) is not unpacked.

The program writes every `<name>.bin` next to the module that reads it (1,897 MB in all). Then it compares all modules and all
binary files of this folder with [MANIFEST.sha256](MANIFEST.sha256), which lists their SHA-256, that of a binary file in its
unpacked form. It needs Python 3.8 or later with its standard library only. Without Python the same is done by

```sh
find Certificates -name '*.bin.xz' -exec xz -dk {} +
for f in Certificates/archives/*.tar.xz; do tar -xJf "$f" -C Certificates; done
```

and, on Linux, the comparison by `cd Certificates && sha256sum --quiet -c MANIFEST.sha256`.
`python3 Certificates/unpack.py --check` repeats the comparison, and `python3 Certificates/unpack.py --clean` removes the
unpacked files again.
