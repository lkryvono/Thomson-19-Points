import Certificates.Candidate.Main
import Certificates.Height.First
import Certificates.Contacts.Main
import Certificates.Height.Second
import Certificates.Separation.Main
import Certificates.Faces.Main
import N19.Fan.Edge
import N19.Table.Triangulation
import N19.Hull.BoundaryTiles
import Certificates.Degree.Main
import Certificates.Balls.Local
import Certificates.Paths.D4
import Certificates.Paths.D5

/-! # The theorem for 19 points

A minimizer has a hull with degrees between 4 and 7. The census lists its triangulation, and a certificate of the table, of a small tree or of a tree with balls treats it: the energy is too large, or
the minimizer is the reference configuration. -/
noncomputable section
namespace N19
open Finset CaseGeometry N19.Near N19.Hull N19.Lab CAP.Census

/-- the facts on minimizers that the certificates use, all proved -/
theorem known {p : Fin 9 → ℝ} (ad : admissible (conf p)) (lt : energy (conf p) < U) : Known := by
  have h07 : S07 := Two.s07 ⟨conf p, ad, lt⟩
  have h11 : S11 := Two.s11 h07 Two.s10
  have h19 : S19 := Two.s19 h07
  exact ⟨h07, h11, Pole.s15 h07 h11 h19, h19, S23_of h07 h19⟩

/-- **Every minimizer is the reference configuration.** -/
theorem unique {p : Fin 9 → ℝ} (hp : Critical p) (K : Known) {Y : Config} (hY : minimizes Y) : Congruent Y (conf p) := by
  have cap : ∀ n : V, ‖n‖ = 1 → ∃ i, cap% < inner ℝ n (Y i) := K.h19 Y hY
  have h0 : (0 : ℝ) ≤ cap% := by norm_num
  let A : Faceted Y := chooseFacets hY.1 h0 cap
  have c0 := A.compat hY.1 h0 cap (K.h15 Y hY A)
  obtain ⟨T, c, f, r, h⟩ := flag_exists K.h15 K.h19 hY A (Deg.deg_le K hY c0)
  have m : Min (Slab.X0 p) Y := min_of K.h07 (refX_admissible hp _) hY
  have d := Slab.dones hp
  have g : Good (Slab.X0 p) Y := by
    rcases h with h | h
    · exact Left.D4.all K d hY c (Census.D4.complete Label T r h f) m
    · exact Left.D5.all K d hY c (Census.D5.complete Label T r h f) m
  exact Good.conf g

/-- The energy does not depend on the order of the points. -/
theorem energy_perm (Y : Config) (σ : Equiv.Perm Label) : energy (Y ∘ σ) = energy Y := energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩

/-- **The theorem for 19 points.** -/
theorem thm19 : Thm19 := by
  obtain ⟨p, hp, un, dg, e1, e2, ad, sy⟩ := S06_proof
  have lt : energy (conf p) < U := e2.trans (by unfold e0 U; norm_num)
  have K := known ad lt
  obtain ⟨Z, hZ⟩ := exists_minimizer (conf p) ad
  have eZ : energy Z = F p := energy_congruent (unique hp K hZ)
  refine ⟨p, hp, un, dg, e1, e2, ad, fun Y hY => ⟨eZ ▸ hZ.2 Y hY, fun e => unique hp K ⟨hY, fun W hW => ?_⟩, fun c => energy_congruent c⟩, sy⟩
  rw [e, ← eZ]; exact hZ.2 W hW
end N19
