# The Thomson problem for 19 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=19$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of one point on an axis, of three pairs of points and of three sets of four points,
that its symmetry group is the group $C_{2v}$ of order four, that its convex hull is a polyhedron
with 50 edges and 33 faces, 32 triangles and one rectangle, and where it lies: the minimizer is
determined by nine numbers, which are given up to $10^{-100}$, and the minimal energy is given up
to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$C_{2v}$, which consists of the identity, the rotation by $\pi$ about the axis, and the reflections
in two perpendicular planes through the axis. These four map the minimizer onto itself, and no other
orthogonal transformation does. The points are seven orbits of the group: the point on the axis, one
pair of points in one of the two planes, two pairs in the other one, and three sets of four points
outside these planes. The second part is the polyhedron: the points are the vertices of a convex
polyhedron with 50 edges and 33 faces, and the theorem lists the edges and the faces. The four
points of one orbit lie in a plane perpendicular to the axis and are the corners of a rectangle; all
other faces are triangles. Five of the points have six neighbours, and the other fourteen have five, as the
list of the edges shows. The group contains reflections, so the minimizer is not chiral: its mirror
image arises from it by a rotation.

The picture shows this polyhedron.

![The minimizer for 19 points on the unit sphere, rotating about its twofold axis.](Visualization/thomson-19-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{18})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 18}\frac{1}{\lVert y_i-y_j\rVert}.
```

For nine real numbers $p=(p_0,\ldots,p_8)$ let $X(p)=(x_0,\ldots,x_{18})$ be the following
nineteen points of $S^2$. Each point is given by its direction: the point is the vector of the
table divided by its length.

| Points | Directions |
| --- | --- |
| $x_0$ | $(0,0,1)$ |
| $x_1,x_2,x_3,x_4$ | $(p_0,1,p_1)$, $(p_0,-1,p_1)$, $(-p_0,1,p_1)$, $(-p_0,-1,p_1)$ |
| $x_5,x_6$ | $(1,0,p_2)$, $(-1,0,p_2)$ |
| $x_7,x_8,x_9,x_{10}$ | $(1,p_3,p_4)$, $(1,-p_3,p_4)$, $(-1,p_3,p_4)$, $(-1,-p_3,p_4)$ |
| $x_{11},x_{12}$ | $(0,1,p_5)$, $(0,-1,p_5)$ |
| $x_{13},x_{14}$ | $(1,0,p_6)$, $(-1,0,p_6)$ |
| $x_{15},x_{16},x_{17},x_{18}$ | $(p_7,p_8,-1)$, $(p_7,-p_8,-1)$, $(-p_7,p_8,-1)$, $(-p_7,-p_8,-1)$ |

The axis is the third coordinate axis. It contains the point $x_0$. For signs
$s,t\in\lbrace1,-1\rbrace$ let

```math
S_{s,t}(v_0,v_1,v_2)=(s\,v_0,\ t\,v_1,\ v_2).
```

The map $S_{-1,-1}$ is the rotation by $\pi$ about the axis, $S_{-1,1}$ is the reflection in the
plane $v_0=0$, which contains the points $x_0,x_{11},x_{12}$, and $S_{1,-1}$ is the reflection in the
plane $v_1=0$, which contains the points $x_0,x_5,x_6,x_{13},x_{14}$. Each row of the table is mapped
onto itself by the four maps. Let

```math
\begin{aligned}
d_0&=0.57562744045564095940049970994741048062737192144059\\
&\qquad\,\,65515043512511817651834342434212756634625825195783,\\
d_1&=0.95705657895877163222753717666271637611769760059824\\
&\qquad\,\,05420798779434846918780362335171242159503403885270,\\
d_2&=0.64207821637755201104892889225198005422563129761381\\
&\qquad\,\,07447194567058902898809378130133608815660606353816,\\
d_3&=0.96565595955496607469084699604210788354765330199805\\
&\qquad\,\,38975559552660092676543845367490550327616389377454,\\
d_4&=-0.09858562099522151733824641701538526499305838662545\\
&\qquad\,\,\,\,\,\,67683066184697631712433346687569526321444973204117,\\
d_5&=-0.20061673891071636120971531701846020651349634086203\\
&\qquad\,\,\,\,\,\,21352577107459241000789163058053257893114718001450,\\
d_6&=-0.35283750857698682447251051464767523626413102560374\\
&\qquad\,\,\,\,\,\,26713785065186162842350601629497057453005522918373,\\
d_7&=0.46405727845357193592292174233828640505597451155663\\
&\qquad\,\,56480996142149849674124442637915520956716423513003,\\
d_8&=0.51064533104954330815335060998621192036616935286479\\
&\qquad\,\,15828483616704677530332416322860259325412750789541,\\
E_0&=135.08946755667934202358690210110662785170683764384896\\
&\qquad\,\,\,\,\,\,\,41467259976442312359136922882626781287757067835785.
\end{aligned}
```

The two lines of digits of each number are one number with 100 decimal places. The first property of
the theorem uses the following numbers with six decimal places:

```math
\begin{aligned}
(c_0,\ldots,c_4)&=(0.575627,\,0.957057,\,0.642078,\,0.965656,\,-0.098586),\\
(c_5,\ldots,c_8)&=(-0.200617,\,-0.352838,\,0.464057,\,0.510645).
\end{aligned}
```

## Formalized theorem

**Theorem.** There exist nine real numbers $p=(p_0,\ldots,p_8)$ with

```math
d_k\lt p_k\lt d_k+10^{-100}\qquad(k=0,\ldots,8)
```

such that the configuration $X=X(p)$ has the following properties:

1. The point $p$ is the only critical point of the energy near these numbers: it is the only point
   $q=(q_0,\ldots,q_8)$ of the box $|q_k-c_k|\le10^{-6}$ $(k=0,\ldots,8)$ at which the nine partial
   derivatives of the function $q\mapsto E(X(q))$ vanish.
2. $X$ consists of 19 distinct points of $S^2$. Every configuration $Y$ of 19 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the group $C_{2v}$ of order four: the maps $S_{s,t}$ map the set
   $\lbrace x_0,\ldots,x_{18}\rbrace$ onto itself, and they are the only orthogonal transformations of
   $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 19 vertices, 50 edges and 33 faces, 32 triangles and
   one rectangle. The triangles have the corners $x_i,x_j,x_k$ for the 32 triples $(i,j,k)$ below, the
   rectangle has the corners $x_{15},x_{16},x_{18},x_{17}$ in this cyclic order, and the edges are the
   50 sides of these faces. Precisely: if a plane has all points of $X$ on one side and contains at
   least one of them, then the points of $X$ in the plane are a single point, or the two end points of
   an edge, or the corners of a face; and every point, every edge and every face arises from such a
   plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 32 triples of the triangles are

```math
\begin{gathered}
(0,1,3),\ (0,1,5),\ (0,2,4),\ (0,2,5),\ (0,3,6),\ (0,4,6),\ (1,3,11),\\
(1,5,7),\ (1,7,11),\ (2,4,12),\ (2,5,8),\ (2,8,12),\ (3,6,9),\ (3,9,11),\\
(4,6,10),\ (4,10,12),\ (5,7,13),\ (5,8,13),\ (6,9,14),\ (6,10,14),\ (7,11,15),\\
(7,13,15),\ (8,12,16),\ (8,13,16),\ (9,11,17),\ (9,14,17),\ (10,12,18),\ (10,14,18),\\
(11,15,17),\ (12,16,18),\ (13,15,16),\ (14,17,18).
\end{gathered}
```

The first property determines $p$. For the positive numbers $p_k$ the digits of $d_k$ are the first
100 decimal places, and $d_4,d_5,d_6$ are the negative numbers $p_4,p_5,p_6$ rounded down to 100
decimal places. By the second property every minimizer arises from $X$ by an orthogonal
transformation $U$ and a relabelling. So its symmetry group consists of the four transformations
$USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull is a polyhedron with
the same edges and faces after the relabelling. By the fifth property the digits of $E_0$ are the
first 100 decimal places of the minimal energy.

`thomson_19_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib. In it `p₀ k` is the number $d_k$, and in the definitions below `p₁ k` is the number $c_k$.

```lean
theorem thomson_19_points :
    ∃ p : Fin 9 → ℝ,
      (∀ k, p₀ k < p k ∧ p k < p₀ k + 1 / 10 ^ 100) ∧
      (∀ q, IsCriticalPoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) ∧
      HasSymmetryGroupC2v (X p) ∧
      IsPolyhedron (X p) ∧
      E₀ < E (X p) ∧ E (X p) < E₀ + 1 / 10 ^ 100
```

The configuration and the first property are the following definitions of the same file. Here
`!₂[x, y, z]` is the vector with the coordinates $(x,y,z)$, `![x₀, …, x₁₈]` is the family with these
entries, `Function.update p k t` is the point `p` with its coordinate `p k` replaced by `t`, and
`HasDerivAt f 0 a` says that the function `f` has the derivative $0$ at `a`.

```lean
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

def X (p : Fin 9 → ℝ) : Fin 19 → Point :=
  ![direction 0 0 1,
    direction (p 0) 1 (p 1), direction (p 0) (-1) (p 1),
      direction (-p 0) 1 (p 1), direction (-p 0) (-1) (p 1),
    direction 1 0 (p 2), direction (-1) 0 (p 2),
    direction 1 (p 3) (p 4), direction 1 (-p 3) (p 4),
      direction (-1) (p 3) (p 4), direction (-1) (-p 3) (p 4),
    direction 0 1 (p 5), direction 0 (-1) (p 5),
    direction 1 0 (p 6), direction (-1) 0 (p 6),
    direction (p 7) (p 8) (-1), direction (p 7) (-p 8) (-1),
      direction (-p 7) (p 8) (-1), direction (-p 7) (-p 8) (-1)]

def IsCriticalPoint (p : Fin 9 → ℝ) : Prop :=
  (∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => E (X (Function.update p k t))) 0 (p k)
```

The third and the fourth property are the following definitions. In the first two `signChange s t` is
the map $S_{s,t}$, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto itself.
In the other two `edges`, `triangles` and `rectangles` are the lists of the 50 edges, of the 32
triples and of the rectangle, and `inner ℝ u p` is the inner product. Lean numbers the coordinates
from 0 to 2, as above.

```lean
def signChange (s t : ℝ) (v : Point) : Point :=
  !₂[s * v 0, t * v 1, v 2]

def HasSymmetryGroupC2v (Z : Fin 19 → Point) : Prop :=
  (∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → IsSymmetry (signChange s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ⇑U = signChange s t

def IsFace (Z : Fin 19 → Point) (S : Set (Fin 19)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 19 → Point) : Prop :=
  ∀ S : Set (Fin 19), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨
        (∃ i j k l, (i, j, k, l) ∈ rectangles ∧ S = {i, j, k, l})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_19_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

[AnalyticArguments](AnalyticArguments) contains the mathematical proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library.
- [Certificates/Theorem/Thomson19.lean](Certificates/Theorem/Thomson19.lean): the end of the proof.
  `N19.thm19` is the theorem without the polyhedron, in the notation of the library; its statement
  `N19.Thm19` is in [LeanCode/N19/Statement.lean](LeanCode/N19/Statement.lean). `N19.unique` says that
  every minimizer is congruent to $X$.
- [LeanCode/N19/Interface.lean](LeanCode/N19/Interface.lean): the statements on the distances and on
  the convex hull of a minimizer, named `N19.S07` to `N19.S23`. Their proofs are in
  [Certificates/Separation](Certificates/Separation) (least distance),
  [Certificates/Height](Certificates/Height) (supporting planes),
  [Certificates/Contacts](Certificates/Contacts) (contacts are edges) and
  [Certificates/Faces](Certificates/Faces) (cycles of three edges).
- [LeanCode/N19/Bound/Energy.lean](LeanCode/N19/Bound/Energy.lean): the energy bound for a
  triangulation (`N19.Hull.cert_energy`), and [LeanCode/N19/Bound/Cert.lean](LeanCode/N19/Bound/Cert.lean):
  what an accepted certificate says (`N19.Hull.cert_red`). The checker is in
  [LeanCode/CAP/Face](LeanCode/CAP/Face).
- [Certificates/Degree/Main.lean](Certificates/Degree/Main.lean): no vertex has more than seven
  neighbours (`N19.Deg.deg_le`).
- [Certificates/Census/D4/All.lean](Certificates/Census/D4/All.lean) and
  [Certificates/Census/D5/All.lean](Certificates/Census/D5/All.lean): the census
  (`N19.Census.D4.complete`, `N19.Census.D5.complete`), with its checker in
  [LeanCode/CAP/Census](LeanCode/CAP/Census).
- [Certificates/Table/AS.lean](Certificates/Table/AS.lean): the table and what its evaluation says
  (`N19.Table.A.excl`), with the circuit in [LeanCode/CAP/Slice](LeanCode/CAP/Slice).
- [LeanCode/N19/Bound/Tree.lean](LeanCode/N19/Bound/Tree.lean): the soundness of a tree of cases
  (`N19.Hull.trK_sound`). [Certificates/Paths/D4.lean](Certificates/Paths/D4.lean) and
  [Certificates/Paths/D5.lean](Certificates/Paths/D5.lean) combine the table and the trees
  (`N19.Left.D4.all`, `N19.Left.D5.all`).
- [Certificates/Balls/Local.lean](Certificates/Balls/Local.lean): a minimizer near $X$ is
  congruent to $X$ (`N19.Slab.dones`), with the checker in [LeanCode/CAP/Slab](LeanCode/CAP/Slab).
- [Certificates/Valley/Valley.lean](Certificates/Valley/Valley.lean): the neighbourhoods of five
  configurations of the valley (`N19.Quartic.tubes`), and those of 29 further configurations with small energy
  (the files `G….lean`, for example [G25749610c.lean](Certificates/Valley/G25749610c.lean)), with the checker in
  [LeanCode/CAP/Quartic](LeanCode/CAP/Quartic), and
  [LeanCode/N19/Local/Tube.lean](LeanCode/N19/Local/Tube.lean): from a tube to a neighbourhood (`N19.Near.tube`).
- [Certificates/Candidate/Main.lean](Certificates/Candidate/Main.lean): the critical point with the 100
  decimal places of $p$ and the energy, its uniqueness and the symmetry group (`N19.S06_proof`).
- [LeanCode/N19/Minimizer.lean](LeanCode/N19/Minimizer.lean) and
  [LeanCode/N19/Stationary.lean](LeanCode/N19/Stationary.lean): existence of a minimizer
  (`N19.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`N19.stationary_of_minimizes`).
- [LeanCode/N19/Shape/Polyhedron.lean](LeanCode/N19/Shape/Polyhedron.lean): the polyhedron.
  `N19.Shape.polyhedron` proves the statement on the faces for all $p$ with $|p_k-c_k|\le10^{-5}$ for
  $k=0,\ldots,8$. It uses no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 5,029 Lean modules and their data, the kernel checks and the statements that follow from them. The numbers are stored in 4,592 binary files: those of nine large trees and of the tubes `G…` in ten compressed archives (634 MB), the files of the release `certificates` of this repository, and all others in this folder, compressed one by one (77 MB). |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the readers of the binary files (`CAPNumeral`), and the definitions and arguments for 19 points (`N19`): 371 modules. |
| [Visualization](Visualization) | The animation above, an SVG file of 160 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.1 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.1. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile the library,
the certificates and both showcase files, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` needs Python 3 and the ten
archives of the release `certificates` (634 MB). It downloads them with the GitHub command line program
(`gh`, after `gh auth login`). Without `gh`, put the files of the release into the folder
`Certificates/archives`. The program compares the archives with
[Certificates/ARCHIVES.sha256](Certificates/ARCHIVES.sha256), unpacks the data files of the certificates, and compares
all modules and data files with the SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256).

The 5,401 modules of the proof were compiled one by one with Lean 4.33.1 and Mathlib v4.33.1, in 25.9 hours of CPU
time. On 1 January 2027 `lake build` ended without an error in a copy of this repository in
which 1,119 of the 5,402 modules had been built before the proof was complete. Of these only the modules were kept
whose source, data and imports are unchanged; the other 4,283 modules were compiled in this run.
The build of a fresh copy of this repository with the three commands above is not finished yet; its result and its time will
be added here. `LEAN_NUM_THREADS` is the number of modules that are compiled at a time. The memory decides how many these can be:
the largest module, `Certificates.Valley.G11215g5`, needs 25.4 GB, 348 modules need more than 4 GB, and all others less. The
unpacked data files need 1.9 GB of disk space.

The test `#guard_msgs in #print axioms` at the end of [Showcase_WithProofs.lean](Showcase_WithProofs.lean) lists the
axioms that the proof uses, and the build fails if they are not the three standard ones.

## Origin of the proof

The proof is the work of Lukas Liehr. His repository
[Thomson-19-Points](https://github.com/lukasliehr/Thomson-19-Points), in the state of 29 December 2026, contains the
argument with all its parts, the Lean library, the certificates of all parts of the proof outside of nine triangulations,
among them those of the other 1,782 of the 1,791 triangulations, the search programs, and the text of
[AnalyticArguments](AnalyticArguments). The certificates of each of the nine triangulations form three trees: the balance
tree, the outer tree and the inner tree. His repository contains the first two of them, not yet in Lean, and large
unfinished pieces of the inner trees. It also contains his earlier computer-assisted proof of the theorem, which does
not use Lean.

The following was added for this repository.

- The trees of the nine triangulations in Lean: 101113, 101150, 104658, 201501, 209461, 214372, 250304, 250332 and 257496
  ([Certificates/Trees](Certificates/Trees), the files `H<number>….lean`). The inner trees, with 143,842 certificates, were
  computed with his programs and with extensions of them. The outer trees are his.
- The tubes around 29 further configurations with small energy ([Certificates/Valley](Certificates/Valley), the files
  `G….lean`). They make the inner trees small. The centres of eighteen of them were fitted to the boxes that the
  search had to divide (Section 13 of [AnalyticArguments](AnalyticArguments)).
- A smaller bound of the balance, $0.1167$ instead of $0.18$, with new balance trees
  ([Conditions.lean](Certificates/Functions/Conditions.lean), [Wide.lean](Certificates/Valley/Wide.lean)).
- Conditions that join a tube with the balance ([Coupled.lean](Certificates/Valley/Coupled.lean)).
- The step from Lean 4.33.0 to Lean 4.33.1.

The proof was complete in Lean on 31 December 2026.
