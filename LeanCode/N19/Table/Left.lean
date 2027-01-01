import N19.Bound.Tree
import N19.Table.Triangulation
import CAP.Census.Match

/-! # The final paths that a table leaves

Each of them is, with a numbering of its vertices, a triangulation that has a certificate of its own. -/
noncomputable section
namespace N19.Lab
open Finset CAP.Census CAP.Slice CAP.Face.K CaseGeometry N19.Hull

/-- every minimizer with the hull `h` has the property `N` -/
def Treat (N : Config → Prop) (h : Hd) : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) (σ : Equiv.Perm Label), HasHull A h σ → N Y

theorem hull_of {h : Hd} (hE : ∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19) {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) {v : ℕ → Label} (inj : ∀ i < 19, ∀ j < 19, v i = v j → i = j)
    (e : ∀ i < 19, ∀ j < 19, (T.adj (v i) (v j) ↔ (adE 19 h.E).testBit (19 * i + j) = true)) : ∃ σ, HasHull A h σ := by
  have fi : Function.Injective fun i : Label => v i := fun i j q => Fin.ext (inj i i.isLt j j.isLt q)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp fi), fun i j => ?_⟩
  have q := e i i.isLt j j.isLt
  rw [adE_bit hE j.isLt, c.adj] at q
  show adjacent A.mask (v i) (v j) = adjL h i j
  rw [Bool.eq_iff_iff, q, adjL_iff]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  unfold Jn
  rw [and_comm (a := p.2 = i.val)]

/-- the hulls of a list have ends below 19 -/
def endsOK (h : Hd) : Prop := ∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19
theorem ends_of {h : Hd} (H : HdP h) : endsOK h := fun p hp => by have := H.E p hp; omega
/-- **All paths of a group.** `ex`: the paths without a place in `U` are excluded by a table; the others are in the list `l`, and every triangulation of the list is treated. -/
theorem group_sound {N : Config → Prop} {δ m n U : ℕ} {fs : List ℕ} (hn : n ≤ 32 * m) (d31 : δ < 31) {l : List (ℕ × ℕ × Hd)} (h : leftK (fun h : Hd => adE 19 h.E) 19 δ m n fs l U = true)
    (hl : ∀ x ∈ l, endsOK x.2.2 ∧ Treat N x.2.2) {Y : Config} (hY : minimizes Y) {A : Faceted Y} {T : Tri Label} (c : Compat A T) {r : ℕ → Label}
    (ex : ∀ i < m, ∀ g < 32, Ended 32 5 T 19 δ fs.length r fs (m * g + i) → U.testBit (32 * i + g) = false → False) {k : ℕ} (hk : k < n) (hE : Ended 32 5 T 19 δ fs.length r fs k) : N Y := by
  have hm : 0 < m := by omega
  by_cases b : U.testBit (plc m k) = true
  · obtain ⟨x, hx, -, t⟩ := leftK_sound hn hk h b
    obtain ⟨v, inj, e⟩ := match_sound (by norm_num) (Fintype.card_fin 19) d31 t hE
    obtain ⟨h1, h2⟩ := hl x hx
    obtain ⟨σ, hσ⟩ := hull_of h1 c inj e
    exact h2 Y hY A σ hσ
  · exact (ex (k % m) (Nat.mod_lt _ hm) (k / m) ((Nat.div_lt_iff_lt_mul hm).mpr (by omega)) (by rw [Nat.div_add_mod]; exact hE) (show U.testBit (plc m k) = false from Bool.eq_false_iff.mpr b)).elim
end N19.Lab
