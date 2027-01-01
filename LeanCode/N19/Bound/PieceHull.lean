import N19.Bound.PieceSer
import N19.Fan.Edge

/-! # A certificate and the geometry of a hull

`piece_energy`: a certificate that passes the test gives a lower bound for the energy of every minimizer whose hull is the triangulation of the
certificate and whose edges have products in the ranges of the certificate. -/
noncomputable section
namespace N19.Hull
open Finset CAP.Face CAP.Face.K CaseGeometry
open scoped RealInnerProductSpace
local notation "B" => (4294967296 : ℕ)

/-- the point with the number `n` of the certificate -/
def lb (σ : Equiv.Perm Label) (n : ℕ) : Label := σ (Fin.ofNat 19 n)
/-- the number of a point -/
def nu (σ : Equiv.Perm Label) (x : Label) : ℕ := (σ.symm x).val
variable {σ : Equiv.Perm Label}
theorem nu_lt (x : Label) : nu σ x < 19 := (σ.symm x).isLt
theorem lb_nu (x : Label) : lb σ (nu σ x) = x := by
  unfold lb nu
  rw [show Fin.ofNat 19 (σ.symm x).val = σ.symm x from Fin.ext (Nat.mod_eq_of_lt (σ.symm x).isLt), Equiv.apply_symm_apply]
theorem nu_lb {n : ℕ} (h : n < 19) : nu σ (lb σ n) = n := by
  unfold lb nu; rw [Equiv.symm_apply_apply]; exact Nat.mod_eq_of_lt h
theorem lb_inj {a b : ℕ} (ha : a < 19) (hb : b < 19) (h : lb σ a = lb σ b) : a = b := by rw [← nu_lb (σ := σ) ha, h, nu_lb hb]

/-- the sides of a face: apex, ends, number of the edge, sign -/
def sides (a : Fa) : List (ℕ × ℕ × ℕ × ℕ × Bool) := [(a.x1, a.x2, a.x3, a.e1, a.s1), (a.x2, a.x1, a.x3, a.e2, a.s2), (a.x3, a.x1, a.x2, a.e3, a.s3)]
/-- `p` joins `y, z` -/
def Jn (a b y z : ℕ) : Prop := (a = y ∧ b = z) ∨ (a = z ∧ b = y)
instance (a b y z : ℕ) : Decidable (Jn a b y z) := by unfold Jn; infer_instance

/-- **The triangulation of a certificate.** -/
structure Comb (r : ℕ) (E : List Ed) (F : List Fa) (Ns : List (ℕ × ℕ × ℕ)) : Prop where
  lE : ∀ e < E.length, (edAt E e).y < 19 ∧ (edAt E e).z < 19
  uE : ∀ e < E.length, ∀ e' < E.length, ∀ y z, isE E e y z = true → isE E e' y z = true → e = e'
  lF : ∀ a ∈ F, (a.x1 < 19 ∧ a.x2 < 19 ∧ a.x3 < 19) ∧ a.x1 ≠ a.x2 ∧ a.x1 ≠ a.x3 ∧ a.x2 ≠ a.x3
  nF : ∀ a ∈ F, a.e1 < E.length ∧ a.e2 < E.length ∧ a.e3 < E.length
  tri : ∀ a ∈ F, adjacent r (Fin.ofNat 19 a.x1) (Fin.ofNat 19 a.x2) = true ∧ adjacent r (Fin.ofNat 19 a.x1) (Fin.ofNat 19 a.x3) = true ∧
    adjacent r (Fin.ofNat 19 a.x2) (Fin.ofNat 19 a.x3) = true
  nT : F.length = 34
  nN : Ns.length = 120
  dF : ∀ i j : Fin F.length, ({F[i].x1, F[i].x2, F[i].x3} : Finset ℕ) = {F[j].x1, F[j].x2, F[j].x3} → i = j
  sg : ∀ a ∈ F, ∀ b ∈ F, ∀ q ∈ sides a, ∀ q' ∈ sides b, q.2.2.2.1 = q'.2.2.2.1 → q.2.2.2.2 = q'.2.2.2.2 → a = b
  lN : ∀ p ∈ Ns, (p.1 < 19 ∧ p.2.1 < 19) ∧ p.1 ≠ p.2.1 ∧ adjacent r (Fin.ofNat 19 p.1) (Fin.ofNat 19 p.2.1) = false
  cN : ∀ y z : Label, y ≠ z → adjacent r y z = false → ∃ p ∈ Ns, Jn p.1 p.2.1 y.val z.val
  dN : ∀ i j : Fin Ns.length, ∀ y z, Jn Ns[i].1 Ns[i].2.1 y z → Jn Ns[j].1 Ns[j].2.1 y z → i = j

theorem isE_iff {E : List Ed} {e a b : ℕ} : isE E e a b = true ↔ Jn (edAt E e).y (edAt E e).z a b := by
  unfold isE Jn
  have q : ∀ x y : ℕ, Nat.beq x y = true ↔ x = y := fun x y => ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl x⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, q]

/-! ### Circumradius -/
theorem circ_of {u v w : ℝ} (hv : v < 1) (hw : w < 1) (h : 0 ≤ supportPoly u v w cap%) :
    Circ ((180960000 : ℕ) / 100000000) (2 - 2 * u) ((2 - 2 * v) + (2 - 2 * w)) := by
  unfold supportPoly at h
  unfold Circ
  set a := 2 - 2 * u with ha
  set b := 2 - 2 * v with hb
  set c := 2 - 2 * w with hc
  have b0 : 0 < b := by rw [hb]; linarith
  have c0 : 0 < c := by rw [hc]; linarith
  have key : 45240000 / 100000000 * (a - (b + c)) ^ 2 ≤ b * c * (4 * (45240000 / 100000000) - a) := by
    have : 0 ≤ 4 * b * c - (a - (b + c)) ^ 2 - a * b * c - 4 * (2 * cap% ^ 2 / (1 - cap% ^ 2)) * (a * b * c / 8) := by
      refine (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h).trans (le_of_eq ?_)
      rw [ha, hb, hc]; ring
    norm_num at this ⊢
    linarith
  have bc : 0 < b * c := mul_pos b0 c0
  have pos : 0 ≤ 4 * (45240000 / 100000000) - a := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg bc neg
    have := sq_nonneg (a - (b + c))
    linarith
  have am : b * c ≤ (b + c) ^ 2 / 4 := by nlinarith [sq_nonneg (b - c)]
  have := mul_le_mul_of_nonneg_right am pos
  push_cast
  linarith

/-! ### Sums over lists with keys -/
theorem list_sum_fin {α : Type*} (l : List α) (f : α → ℝ) : (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

section key
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]
/-- the value at `s`: sum over all `i` with the key `s` -/
def at_ (k : ι → κ) (v : ι → ℝ) (s : κ) : ℝ := ∑ i, if k i = s then v i else 0
theorem at_eq {k : ι → κ} (inj : ∀ i j, k i = k j → i = j) (v : ι → ℝ) (i : ι) : at_ k v (k i) = v i := by
  classical
  unfold at_
  rw [sum_eq_single i (fun j _ ne => if_neg fun h => ne (inj j i h)) (fun h => absurd (mem_univ i) h), if_pos rfl]
theorem at_sum {k : ι → κ} (v : ι → ℝ) {S : Finset κ} (h : ∀ i, k i ∈ S) : ∑ s ∈ S, at_ k v s = ∑ i, v i := by
  unfold at_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq, if_pos (h i)]
end key
end N19.Hull
