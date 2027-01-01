import N19.Fan.Edge
import N19.Hull.LowerDegree
import N19.Hull.EulerPhysical
import N19.Bound.HullBound
import CAP.Census.Few

/-! # The hull of a minimizer as an input of the census -/
noncomputable section
namespace N19.CaseGeometry
open Finset CAP.Census

/-- the triangulation `T` has the edges of the hull, and its triangles are the tiles -/
structure Compat {Y : Config} (A : Faceted Y) (T : Tri Label) : Prop where
  adj : ∀ x y, T.adj x y ↔ adjacent A.mask x y = true
  tile : ∀ x y, T.adj x y → {x, y, T.ap x y} ∈ A.tiles
  ap : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → {x, y, z} ∈ A.tiles → T.ap x y = z ∨ T.ap y x = z
  ne : ∀ x y, T.adj x y → T.ap x y ≠ T.ap y x

namespace Faceted
variable {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < inner ℝ n (Y i)) (facial : faces A.mask ⊆ A.tiles)
include hy hh cap facial
theorem turn_of {x y : Label} (e : adjacent A.mask x y = true) : A.positiveFace x y (A.nextLabel x y) ∧ A.atlas.Tri x y (A.nextLabel x y) :=
  have p := A.next_spec (A.positive_exists hy hh cap facial e)
  ⟨p, A.face_turn hy hh cap facial p⟩
/-- the hull with its orientation -/
def tri : Tri Label where
  adj x y := adjacent A.mask x y = true
  symm e := (A.mask_sym ..).trans e
  irr e := ((A.edge ..).mp e).1
  ap x y := A.nextLabel x y
  ap_adj e := (A.turn_of hy hh cap facial e).2.b.edge
  ap_rot e := (A.turn_of hy hh cap facial e).2.b.next
  star v s hs hc a ha := by
    obtain ⟨b, sb, eb⟩ := hs
    exact A.local_cycle hy hh cap facial v s (fun x e px => hc x px ((A.mask_sym ..).trans e)) b ((A.mask_sym ..).trans eb) sb a ((A.mask_sym ..).trans ha)
  conn s hs hc a := by
    obtain ⟨b, sb⟩ := hs
    have present (x) : x ∈ Hull27.support (adjacent A.mask) := by
      obtain ⟨y, hy⟩ := A.neighbors_nonempty hy hh cap x
      exact Hull27.mem_support.mpr ⟨y, (A.neighbor_iff ..).mp hy⟩
    exact A.connected_graph hy hh cap s (fun i j _ _ e p => hc i j p e) b (present _) sb a (present _)
theorem compat : Compat A (A.tri hy hh cap facial) where
  adj _ _ := Iff.rfl
  tile x y e := facial (triangle_in_faces A.mask_sym (A.turn_of hy hh cap facial e).1.1)
  ap x y z xy yz xz t := by
    have tr := A.tile_triangle xy xz yz t
    have un := fun {a b c : Label} (p : A.positiveFace a b c) => A.unique_next (A.positive_exists hy hh cap facial p.1.2.2.2.1) p
    rcases A.face_or_reverse hy hh cap facial tr with p | p
    · exact .inl (un p)
    · exact .inr (un (A.positive_rotate p))
  ne x y e h := by
    have p := (A.turn_of hy hh cap facial e).1.2
    have q := (A.turn_of hy hh cap facial ((A.mask_sym ..).trans e)).1
    rw [show A.nextLabel y x = A.nextLabel x y from h.symm] at q
    have q := (A.positive_rotate q).2
    rw [side_reverse] at q
    have r := (A.positive_rotate (A.turn_of hy hh cap facial e).1).2
    have r' := (A.positive_rotate (A.positive_rotate (A.turn_of hy hh cap facial e).1)).2
    linarith
theorem deg_eq (v : Label) : (A.tri hy hh cap facial).deg v = (A.atlas.nbr v).card := by
  unfold Tri.deg Hull27.Atlas.nbr; congr!
theorem deg_sum : (∑ v, (A.tri hy hh cap facial).deg v) = 102 := by
  rw [← (A.sphere_counts hy hh cap facial fun i => A.lower_degree hy hh cap facial i).2]
  exact sum_congr rfl fun v _ => A.deg_eq hy hh cap facial v
theorem deg_low (v : Label) : 4 ≤ (A.tri hy hh cap facial).deg v := by rw [A.deg_eq hy hh cap facial]; exact A.lower_degree hy hh cap facial v
open Classical in
theorem two_common {x y : Label} (e : (A.tri hy hh cap facial).adj x y) : (univ.filter fun z => (A.tri hy hh cap facial).adj x z ∧ (A.tri hy hh cap facial).adj y z).card = 2 := by
  have two : (A.common x y).card = 2 := A.two_incident hy hh cap facial x y e
  rw [← two]
  congr 1
  ext z
  rw [mem_filter, A.incident_labels]
  have ir := fun {a b : Label} (h : adjacent A.mask a b = true) => ((A.edge ..).mp h).1
  constructor
  · rintro ⟨-, a, b⟩; exact ⟨ir e, ir b, (ir a).symm, e, b, (A.mask_sym ..).trans a⟩
  · intro t; exact ⟨mem_univ _, (A.mask_sym ..).trans t.2.2.2.2.2, t.2.2.2.2.1⟩
end Faceted

theorem Compat.mirror {Y : Config} {A : Faceted Y} {T : Tri Label} (c : Compat A T) : Compat A T.mirror where
  adj := c.adj
  tile x y e := by
    have := c.tile y x (T.symm e)
    have q : ({x, y, T.mirror.ap x y} : Finset Label) = {y, x, T.ap y x} := by ext; simp only [mem_insert, mem_singleton]; exact or_left_comm
    rw [q]; exact this
  ap x y z xy yz xz t := (c.ap x y z xy yz xz t).symm
  ne x y e := (c.ne x y e).symm

/-- **The hull of a minimizer with degrees of at most `Δ` is one of the triangulations of the census with a chosen start.** -/
theorem flag_exists (h15 : S15) (h19 : S19) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {Δ : ℕ} (hd : ∀ v, (A.atlas.nbr v).card ≤ Δ) :
    ∃ T : Tri Label, Compat A T ∧ Few Δ T ∧ ∃ r, Flagged T 19 4 r ∨ Flagged T 19 5 r := by
  classical
  have cap : ∀ n : V, ‖n‖ = 1 → ∃ i, cap% < inner ℝ n (Y i) := h19 Y hY
  have fac := h15 Y hY A
  have h0 : (0 : ℝ) ≤ cap% := by norm_num
  let T0 := A.tri hY.1 h0 cap fac
  have c0 : Compat A T0 := A.compat hY.1 h0 cap fac
  have f0 : Few Δ T0 := by
    refine ⟨fun v => by rw [show T0.deg v = _ from A.deg_eq hY.1 h0 cap fac v]; exact hd v, fun x y z1 z2 z3 e a1 a2 a3 b1 b2 b3 => ?_⟩
    have two := A.two_common hY.1 h0 cap fac e
    by_contra! n
    have sub : ({z1, z2, z3} : Finset Label) ⊆ univ.filter fun z => T0.adj x z ∧ T0.adj y z := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption, by assumption⟩
    have := card_le_card sub
    rw [card_eq_three.mpr ⟨z1, z2, z3, n.1, n.2.1, n.2.2, rfl⟩] at this
    have two : (univ.filter fun z => T0.adj x z ∧ T0.adj y z).card = 2 := two
    omega
  have s0 : (∑ v, T0.deg v) = 102 := A.deg_sum hY.1 h0 cap fac
  have l0 : ∀ v, 4 ≤ T0.deg v := A.deg_low hY.1 h0 cap fac
  have use : ∀ δ, (δ = 4 ∨ δ = 5) → (∀ v, δ ≤ T0.deg v) → (∃ v, T0.deg v = δ) → ∃ T : Tri Label, Compat A T ∧ Few Δ T ∧ ∃ r, Flagged T 19 δ r := fun δ hδ low ⟨v, hv⟩ => by
    obtain ⟨T', ht, r, fl⟩ := exists_flagged T0 (N := 19) (Fintype.card_fin 19) low (by rw [s0]) (by omega) hv
    rcases ht with rfl | rfl
    · exact ⟨_, c0, f0, r, fl⟩
    · exact ⟨_, c0.mirror, f0.mirror, r, fl⟩
  by_cases four : ∃ v, T0.deg v = 4
  · obtain ⟨T, a, b, r, c⟩ := use 4 (.inl rfl) l0 four
    exact ⟨T, a, b, r, .inl c⟩
  · have l5 : ∀ v, 5 ≤ T0.deg v := fun v => by have := l0 v; have : T0.deg v ≠ 4 := fun e => four ⟨v, e⟩; omega
    have five : ∃ v, T0.deg v = 5 := by
      by_contra! n
      have : ∑ v : Label, 6 ≤ ∑ v, T0.deg v := sum_le_sum fun v _ => by have := l5 v; have := n v; omega
      rw [s0, sum_const, card_univ, Fintype.card_fin] at this
      norm_num at this
    obtain ⟨T, a, b, r, c⟩ := use 5 (.inr rfl) l5 five
    exact ⟨T, a, b, r, .inr c⟩
end N19.CaseGeometry
