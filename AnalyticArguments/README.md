# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

* Sections 1 and 2 state the theorem and give the plan: the convex hull of a global minimizer is a
  triangulation of the sphere, an energy bound for this triangulation is compared with the least energy,
  and a minimizer that the bound does not exclude lies in one of finitely many tubes around configurations with
  small energy, most of them in a valley in which the energy grows very slowly. They list the statements that connect the parts, `S06` to `S23`, and
  derive the theorem from them.
* Sections 3 and 4 contain the existence of a minimizer, the equations of equilibrium with their linear
  consequences, and the configuration $X(p)$: the energy as a function of nine parameters is
  strongly convex near the numbers of the theorem, so that it has one critical point there, and interval
  arithmetic with integers gives 100 decimal places. The Lean files are
  [Minimizer.lean](../LeanCode/N19/Minimizer.lean), [Stationary.lean](../LeanCode/N19/Stationary.lean) and
  those of [LeanCode/N19/Candidate](../LeanCode/N19/Candidate) and
  [Certificates/Candidate](../Certificates/Candidate).
* Section 5 proves the bounds for sums over all pairs of points and derives the least distance of two
  points of a minimizer and the height of the supporting planes of its convex hull. The Lean files are those
  of [LeanCode/N19/Zonal](../LeanCode/N19/Zonal), [LeanCode/N19/Two](../LeanCode/N19/Two),
  [Certificates/Separation](../Certificates/Separation) and
  [Certificates/Height](../Certificates/Height).
* Section 6 makes the convex hull a triangulation with 51 edges and 34 triangles, and proves that two
  points with a small distance are joined by an edge, that every cycle of three edges bounds a triangle, and
  that every vertex has at least four neighbours. The Lean files are those of
  [LeanCode/N19/Hull](../LeanCode/N19/Hull), [Fan](../LeanCode/N19/Fan), [Pole](../LeanCode/N19/Pole),
  [Certificates/Contacts](../Certificates/Contacts) and
  [Certificates/Faces](../Certificates/Faces).
* Section 7 is the energy bound for a fixed triangulation, with its functions on a grid and its test in
  the kernel. Section 8 applies it to all triangulations with a vertex of a given degree and excludes the
  degrees from eight on. The Lean files are those of [LeanCode/N19/Bound](../LeanCode/N19/Bound),
  [LeanCode/CAP/Face](../LeanCode/CAP/Face), [LeanCode/N19/Degree](../LeanCode/N19/Degree) and
  [Certificates/Degree](../Certificates/Degree).
* Sections 9 and 10 contain the enumeration of the triangulations and the table that excludes almost all of
  them, many at a time. The Lean files are those of [LeanCode/CAP/Census](../LeanCode/CAP/Census),
  [LeanCode/CAP/Slice](../LeanCode/CAP/Slice), [LeanCode/N19/Table](../LeanCode/N19/Table),
  [Certificates/Census](../Certificates/Census) and [Certificates/Table](../Certificates/Table).
* Section 11 treats the remaining 1,791 triangulations: single certificates, trees of cases, and trees
  whose certificates use the tubes. Section 12 proves that a minimizer near $X$ is congruent to $X$, and
  Section 13 proves the same for a minimizer in one of the tubes. The Lean files are those of
  [Certificates/Trees](../Certificates/Trees), [Certificates/Paths](../Certificates/Paths),
  [LeanCode/CAP/Slab](../LeanCode/CAP/Slab), [LeanCode/CAP/Quartic](../LeanCode/CAP/Quartic),
  [LeanCode/N19/Local](../LeanCode/N19/Local), [Certificates/Balls](../Certificates/Balls) and
  [Certificates/Valley](../Certificates/Valley).
* Sections 14 and 15 determine the symmetry group and prove that the convex hull of $X$ is a polyhedron with
  50 edges, 32 triangles and one rectangle. The Lean files are
  [Certificates/Candidate/Sym.lean](../Certificates/Candidate/Sym.lean) and
  [LeanCode/N19/Shape/Polyhedron.lean](../LeanCode/N19/Shape/Polyhedron.lean).
* Section 16 lists the parts of the proof in Lean and compares the proof with an earlier one, which does
  not use Lean.

The note numbers the nineteen points as the statement of [Showcase.lean](../Showcase.lean) does, from top to
bottom. The library uses another order; Section 1 of the note gives both numbers of every point.
