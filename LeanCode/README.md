# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the readers of the binary
files, and the definitions and arguments for nineteen points. The certificates on which the checkers run are
the modules of [Certificates](../Certificates). The folder is the source directory of three Lake libraries;
the module `N19.Bound.Energy` is the file `N19/Bound/Energy.lean`. It contains 371 files with 66,521 lines.

| Path | Contents |
| --- | --- |
| [N19/Model.lean](N19/Model.lean), [N19/Statement.lean](N19/Statement.lean) | Configurations, the energy, the family with nine parameters (`N19.conf`), and the theorem in the form of the proof, as the proposition `N19.Thm19`: the critical point, its digits, minimality and uniqueness, the least energy and the symmetry group. |
| [N19/Interface.lean](N19/Interface.lean) | The statements `S07` to `S23` that connect the parts of the proof, and the constants that they contain. |
| [N19/Minimizer.lean](N19/Minimizer.lean), [N19/Stationary.lean](N19/Stationary.lean) | Existence of a minimizer on a compact set, and the equations of equilibrium at a minimizer. |
| [N19/Zonal](N19/Zonal), [N19/Harmonic.lean](N19/Harmonic.lean) | Legendre polynomials, the addition theorem for spherical harmonics, and the lower bounds for sums over all pairs of points. |
| [N19/Two](N19/Two) | Bounds with two, three or four marked points: the inequalities behind the least distance, the height of the supporting planes and the theorem that contacts are edges, with the checkers for these inequalities. |
| [N19/Hull](N19/Hull) | The convex hull as a triangulation of the sphere: faces, cyclic order of the neighbours, angle sums and Euler's formula. |
| [N19/Fan](N19/Fan), [N19/Pole](N19/Pole) | The planes through an edge or around a point of the hull: the inequality for two adjacent faces (`N19.S23_of`), and the geometry around a vertex with three neighbours. |
| [N19/Bound](N19/Bound) | The energy bound for a fixed triangulation: the inequality (`N19.Hull.cert_energy`), a certificate for a box (`N19.Hull.cert_red`), also with further conditions on the inner products (`N19.Hull.cert_redC`), a tree of cases (`N19.Hull.trK_sound`) and a small tree in one test (`N19.Hull.small_excl`). |
| [N19/Degree](N19/Degree) | The energy bound for all triangulations with a vertex of a given large degree (`N19.Deg.deg_excl`). |
| [N19/Table](N19/Table) | The hull of a minimizer as an object of the census (`N19.CaseGeometry.flag_exists`), the energy bound for a triangulation with labels (`N19.Lab.table_excl`), and the paths of the census that the table leaves (`N19.Lab.group_sound`). |
| [N19/Local](N19/Local) | The valley of the energy: the neighbourhoods of configurations on it (`N19.Near.ch_of`), the tubes (`N19.Near.tube`) and their images in the numbering of a triangulation (`N19.Near.lin_cond`). |
| [N19/Candidate](N19/Candidate) | The formulas for the energy of the family with its first and second derivatives, over the real numbers and in ball arithmetic. |
| [N19/Shape](N19/Shape) | The polyhedron: the definitions of the statement and the theorem on the faces of the convex hull (`N19.Shape.polyhedron`). |
| [CAP/Face](CAP/Face) | The test of a certificate for a triangulation: the functions of a triangle on a grid, the interpolation between the nodes, the evaluation with packed numbers, conditions, and trees. |
| [CAP/Census](CAP/Census), [CAP/Lanes](CAP/Lanes) | The census of the triangulations of the sphere with given bounds for the degrees: the steps of thousands of paths are repeated at the same time, one path in each part of a number. |
| [CAP/Slice](CAP/Slice) | A table evaluated for thousands of labelled triangulations at once, one triangulation for each binary digit. |
| [CAP/Slab](CAP/Slab) | Quadratic lower bounds for the energy of a configuration in equilibrium near a centre, for any number of points, and the uniqueness of a minimizer near a configuration in equilibrium. |
| [CAP/Quartic](CAP/Quartic) | Lower bounds of degree four for the energy near a configuration: sums of squares of polynomials for every pair of points and for all points, and the passage from a tube to a neighbourhood of its centre (`CAP.Quartic.Polar.polar`). |
| [CAP/Pole](CAP/Pole) | The checks for an energy bound in polar coordinates around a point. |
| [CAP/Interval](CAP/Interval), [CAP/TaylorModel](CAP/TaylorModel), [CAP/PSD](CAP/PSD), [CAP/Core](CAP/Core) | Interval arithmetic, Taylor expansions with error bounds, positive definite matrices, and packed arithmetic. |
| [CAPNumeral](CAPNumeral) | The readers of the binary files: `nat% "file" i` is a natural number of a file, and `ce%`, `hd%`, `mx%` and `tr%` are certificates, triangulations, tables and trees. They are elaborators that Lake compiles to native code; they only produce literals, and the kernel checks every statement about them. |

A checker is a function with values in `Bool` that computes with natural numbers. A certificate is accepted
by a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating the
checker; the soundness theorem of the checker turns this into a mathematical statement. The files whose names
end with `Kernel` contain the checkers and import nothing but Lean's core library. No file uses
`native_decide`, `sorry` or an additional axiom.

The checkers in `CAP` do not depend on the number of points, except for a few in `CAP/Face` that are written for
19 vertices, 51 edges and 34 triangles. They are also part of the library
[Lean4CAP](https://github.com/lukasliehr/Lean4CAP).

The files of `N19/Hull`, `N19/Zonal`, `N19/Two` and `N19/Fan` were adapted from the Lean proof of the
theorem for 21 points, [Thomson-21-Points](https://github.com/lukasliehr/Thomson-21-Points).

## The labels of the points

The statement of [Showcase.lean](../Showcase.lean) numbers the points from top to bottom, and the library uses
other labels. The file [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) contains the translation
(`label` for the points and `param` for the nine parameters):

| Statement | $x_{0}$ | $x_{1}$ | $x_{2}$ | $x_{3}$ | $x_{4}$ | $x_{5}$ | $x_{6}$ | $x_{7}$ | $x_{8}$ | $x_{9}$ | $x_{10}$ | $x_{11}$ | $x_{12}$ | $x_{13}$ | $x_{14}$ | $x_{15}$ | $x_{16}$ | $x_{17}$ | $x_{18}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Library | 10 | 1 | 5 | 13 | 16 | 0 | 3 | 9 | 8 | 14 | 17 | 11 | 2 | 12 | 15 | 6 | 18 | 7 | 4 |

| Statement | $p_0$ | $p_1$ | $p_2$ | $p_3$ | $p_4$ | $p_5$ | $p_6$ | $p_7$ | $p_8$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Library | 3 | 4 | 0 | 7 | 8 | 1 | 2 | 5 | 6 |

The lists of triangulations number the vertices in their own way, and the theorems relabel the points.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `S06`, `S07`, …, `S23` | The statements that connect the parts of the proof, defined in [N19/Interface.lean](N19/Interface.lean) and [N19/Statement.lean](N19/Statement.lean). [AnalyticArguments](../AnalyticArguments) uses the same names. |
| `A02` to `A41`, blueprint | The numbers of the analytic lemmas in an earlier version of the text. |
| the reference configuration, the critical configuration | The configuration $X(p)$ of the theorem at the critical point. |
| contact, short | Two points are in contact if their distance is at most $1.075$. In the files on the degrees a neighbour is short if its inner product with the vertex is at least $0.50494$. |
| hull | A triangulation of the sphere with 19 vertices, the convex hull of a minimizer whose faces are cut into triangles. Its number, as in `H101150`, is its place in a list of triangulations. |
| node, box | One of the 50 values of the grid for the inner product of an edge; a box prescribes a range between two nodes for every edge. |
| transfer | A function of the length of an edge that is added to the bound of one of the two triangles at this edge and subtracted from the other one. |
| label, colour, key | One of sixteen kinds of vertices in the table, its rest modulo four, and the label of a corner together with the colour of the vertex behind the opposite side. |
| lane, slice | One of many equal parts of a large number; a part with one binary digit. |
| ball, slab | A set of configurations with inner products close to those of a table; a part of a ball in the valley of the energy. |
| `V0`, `V1`, `W80` | The two balls near the minimizer, and a ball around another configuration with small energy. |
| chart, core | The neighbourhood of a configuration of the valley with its coordinates; a region in it that was treated before. The charts are named `A0`, `A3`, `A6`, `A9`, `A12` (first layer, small radius), `B1`, `B3`, `B6`, `B9`, `B11` (second layer) and `D1`, `D3`, `D6`, `D9`, `D11` (third layer, large radius); the charts `G…` belong to 29 further configurations with small energy; `G62016` is a larger neighbourhood of the centre of `D6`. |
| tube | The set of the configurations close to the linear images of the centre of a chart, given by a linear inequality for the inner products. |
| condition | An inequality for the inner products that a certificate may use: a minimizer in the box violates one of the conditions. |
| `Certificates/gen/…`, `certgen/…` and other programs | The programs that computed the certificates and wrote the modules of [Certificates](../Certificates). They are not part of this repository, and nothing in the verification depends on them. |
