import Certificates.Faces.Cert
import N19.Pole.Ser
import Certificates.Faces.A
import Certificates.Faces.B
import Certificates.Faces.Pole1
import Certificates.Faces.Pole3
import Certificates.Faces.Pole4
import Certificates.Faces.Pole5
import N19.Two.Cap
import N19.Interface

/-! # The energy of a configuration with a vertex of degree three

A point `l` with three neighbours: `l`, three corners, three planes through `l` and two corners, and 15 free points. `pole_bound` adds the
inequalities of the certificate: the energy exceeds `U`. All objects are given by their size and by an angle, as in `CAP/Pole/Check.lean`. -/

noncomputable section
namespace N19.Pole
open CAP.TaylorModel CAP.Pole Finset

abbrev D : PData := poleD

theorem good : D.Good := ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bd_lt {R G r : ℝ} (r0 : 0 < r) (hr : r ^ 2 = R) (h : Bd true R G) : G < r⁻¹ := by
  rcases h with h | ⟨-, h⟩
  · exact h.trans (inv_pos.mpr r0)
  · by_contra! k
    have h1 : 1 ≤ r * G := by have := mul_le_mul_of_nonneg_left k r0.le; rwa [mul_inv_cancel₀ r0.ne'] at this
    have h2 : 1 ≤ (r * G) ^ 2 := one_le_pow₀ h1
    rw [mul_pow, hr, sq G] at h2
    linarith

theorem den_eq : (D.den : ℝ) = 160000 := by rw [show D.den = 160000 from rfl]; norm_num

/-- The conditions of the certificate. -/
theorem ok_spec : cert.L < 22 ∧ cert.n ≤ cert.L + 1 ∧ 0 < cert.n ∧ 0 < cert.d ∧ cert.gC.length = cert.n ∧ cert.gN.length = cert.n ∧ cert.ex.length = cert.n ∧
    cert.al.length = cert.L + 1 ∧ D.al = cert.al.sum + 2 * cert.ze ∧ okH cert.L cert.n cert.d D.HC cert.gC = true ∧ okH cert.L cert.n cert.d D.HN cert.gN = true ∧
    okM D.S cert.n cert.d D.CC cert.gC cert.gC cert.rho cert.exC cert.exC = true ∧ okM D.S cert.n cert.d D.CN cert.gC cert.gN cert.rho cert.exC cert.exN = true ∧
    okM D.S cert.n cert.d D.NN cert.gN cert.gN cert.rho cert.exN cert.exN = true ∧ D.sC = selfP D.CC ∧ D.sN = selfP D.NN ∧
    okRho D.S cert.L cert.n cert.al cert.rho cert.gC cert.gN = true := by
  have h := cert_ok
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- The shape of a table of vectors. -/
theorem shape {H g : List (List (List ℤ))} (h : okH cert.L cert.n cert.d H g = true) : (∀ k, k < cert.n → (g.getD k []).length = cert.L + 1 - k) ∧
    ∀ k i, k < cert.n → i < cert.L + 1 - k → (ent g k i).length ≤ cert.d := by
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨fun k hk => (h.2.2 k hk).1, fun k i hk hi => ?_⟩
  rw [ent, List.getD_eq_getElem _ _ (by rw [(h.2.2 k hk).1]; exact hi)]
  exact (h.2.2 k hk).2.1 _ (List.getElem_mem _)

theorem shapeM {M g g' e e' : List (List (List ℤ))} (h : okM D.S cert.n cert.d M g g' cert.rho e e' = true) : M.length = cert.d ∧ ∀ r ∈ M, r.length = cert.n := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2.1⟩

/-! ### The kernel for the objects -/

/-- A free point and a corner, a free point and a plane, two corners, a corner and a plane, two planes. -/
def kfc (t T δ : ℝ) : ℝ := cert.Kf cert.gC t (D.nC T) δ
def kfn (t κ δ : ℝ) : ℝ := cert.Kf cert.gN t (D.nN κ) δ
def kcc (T T' δ : ℝ) : ℝ := cert.Km cert.gC cert.gC cert.exC cert.exC (D.nC T) (D.nC T') δ
def kcn (T κ δ : ℝ) : ℝ := cert.Km cert.gC cert.gN cert.exC cert.exN (D.nC T) (D.nN κ) δ
def knn (κ κ' δ : ℝ) : ℝ := cert.Km cert.gN cert.gN cert.exN cert.exN (D.nN κ) (D.nN κ') δ

theorem fc_eq (t T δ : ℝ) : clenR (Real.cos δ) (vecR (D.nC T) (D.rowsF D.HC t)) = kfc t T δ :=
  Kfree_eq (C := cert) ok_spec.1 ok_spec.2.1 ok_spec.2.2.2.1 ok_spec.2.2.2.2.1 ok_spec.2.2.2.2.2.2.2.2.2.1 t _ δ
theorem fn_eq (t κ δ : ℝ) : clenR (Real.cos δ) (vecR (D.nN κ) (D.rowsF D.HN t)) = kfn t κ δ :=
  Kfree_eq (C := cert) ok_spec.1 ok_spec.2.1 ok_spec.2.2.2.1 ok_spec.2.2.2.2.2.1 ok_spec.2.2.2.2.2.2.2.2.2.2.1 t _ δ

theorem exC_len : cert.exC.length = cert.n := by rw [Cert.exC, List.length_map]; exact ok_spec.2.2.2.2.2.2.1
theorem exN_len : cert.exN.length = cert.n := by rw [Cert.exN, List.length_map]; exact ok_spec.2.2.2.2.2.2.1

theorem cc_eq (T T' δ : ℝ) : clenR (Real.cos δ) (vecR (D.nC T') (D.rowsP D.CC (D.nC T))) = kcc T T' δ := by
  obtain ⟨-, h2, -, h4, h5, -, -, -, -, a1, -, a3, -⟩ := ok_spec
  exact Kmark_eq (C := cert) h2 h4 h5 (shape a1).1 (shape a1).2 exC_len a3 _ _ δ
theorem cn_eq (T κ δ : ℝ) : clenR (Real.cos δ) (vecR (D.nN κ) (D.rowsP D.CN (D.nC T))) = kcn T κ δ := by
  obtain ⟨-, h2, -, h4, h5, -, -, -, -, a1, a2, -, a4, -⟩ := ok_spec
  exact Kmark_eq (C := cert) h2 h4 h5 (shape a1).1 (shape a2).2 exC_len a4 _ _ δ
theorem nn_eq (κ κ' δ : ℝ) : clenR (Real.cos δ) (vecR (D.nN κ') (D.rowsP D.NN (D.nN κ))) = knn κ κ' δ := by
  obtain ⟨-, h2, -, h4, -, h6, -, -, -, -, a2, -, -, a5, -⟩ := ok_spec
  exact Kmark_eq (C := cert) h2 h4 h6 (shape a2).1 (shape a2).2 exN_len a5 _ _ δ

theorem sC_eq (T : ℝ) : polyZ D.sC (D.nC T) / 2 ^ (D.S + 2 * D.S) = kcc T T 0 := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, a3, -, -, a6, -⟩ := ok_spec
  rw [← cc_eq, a6]; exact Kself_eq (C := cert) h4 (shapeM a3).1 (shapeM a3).2 _
theorem sN_eq (κ : ℝ) : polyZ D.sN (D.nN κ) / 2 ^ (D.S + 2 * D.S) = knn κ κ 0 := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, -, -, a5, -, a7, -⟩ := ok_spec
  rw [← nn_eq, a7]; exact Kself_eq (C := cert) h4 (shapeM a5).1 (shapeM a5).2 _

/-! ### The inequalities -/

def η (T : ℝ) : ℝ := D.poly D.eta (D.nC T)
def ψc (T : ℝ) : ℝ := D.poly D.psi (D.nC T)
def ξ (κ : ℝ) : ℝ := D.poly D.xi (D.nN κ)
def ψn (κ : ℝ) : ℝ := D.poly D.psn (D.nN κ)
def ζ : ℝ := cert.ze / 2 ^ D.S

theorem h_one : cert.h 1 = (cert.al.sum : ℝ) / 2 ^ D.S := by
  rw [Cert.h]
  have h : ∀ l : List ℤ, (l.sum : ℝ) = ∑ i ∈ range l.length, (l.getD i 0 : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [Int.cast_add, ih]; ring
  rw [h, ok_spec.2.2.2.2.2.2.2.1, sum_div]
  exact sum_congr rfl fun l _ => by rw [Zonal.P_one, mul_one]; rfl

/-- The two potentials of a free point. -/
theorem pot (t : ℝ) : 6 * (D.aF t + D.bF t) = cert.h 1 + 2 * ζ := by
  have e := ok_spec.2.2.2.2.2.2.2.2.1
  rw [PData.aF, h_one, ζ, show ((D.al : ℤ) : ℝ) = ((cert.al.sum + 2 * cert.ze : ℤ) : ℝ) from congrArg _ e]
  push_cast
  have : (0 : ℝ) < 2 ^ D.S := by positivity
  field_simp; ring

theorem al_eq : cert.al = poleAl := by decide +kernel
theorem al_len : poleAl.length = cert.L + 1 := by decide +kernel

theorem ineq2 {r u : ℝ} (r0 : 0.655 ≤ r) (r2 : r ≤ 2) (hu : u = 1 - r ^ 2 / 2) : cert.h u ≤ r⁻¹ := by
  have p : (0 : ℝ) < r := by linarith
  have h := Two.resid_sound (X := poleX) (H := poleH) (S := poleS) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) poleSer_ok p
    (by push_cast; linarith) (by simp only [Two.last]; push_cast; linarith)
  refine le_trans (le_of_eq ?_) h.le
  have hS : (poleS : ℝ) = 2 ^ D.S := by rw [show poleS = 17592186044416 from rfl, show D.S = 44 from rfl]; norm_num
  rw [Cert.h, Two.serD, sum_div, hu, al_len, hS]
  refine sum_congr rfl fun l _ => ?_
  rw [Cert.α, al_eq]
  show _ / 2 ^ D.S * Zonal.D l 0 _ = _
  ring

section
variable {t T κ δ r : ℝ}

theorem ineqA (t0 : 0 ≤ t) (t1 : t ≤ 1.5689) (T0 : 0.3466 ≤ T) (T1 : T ≤ 0.6447) (r0 : 0.655 ≤ r) (hr : r ^ 2 = rA t T (Real.cos δ)) :
    kfc t T δ + D.aF t < r⁻¹ := by
  have h := chkA_sound good chkA_ok t0 (by rw [den_eq, show D.tE = 251024 from rfl]; push_cast; linarith) (T := T) (by rw [den_eq, show D.cA = 55456 from rfl]; push_cast; linarith)
    (by rw [den_eq, show D.cE = 103152 from rfl]; push_cast; linarith) (Real.neg_one_le_cos δ) (Real.cos_le_one δ) (by
      rw [← hr, show D.sepN = 17161 from rfl, show D.sepD = 40000 from rfl]
      · have := pow_le_pow_left₀ (by norm_num) r0 2; norm_num at this ⊢; linarith)
  rw [fc_eq] at h
  exact bd_lt (by linarith) hr h

theorem ineqB (t0 : 0 ≤ t) (t1 : t ≤ 1.5689) (κ0 : 1.1001 ≤ κ) (κ1 : κ ≤ 2.6738) (g : t * Real.cos δ ≤ κ) (r0 : 0 < r) (hr : r ^ 2 = 4 * iq t) :
    kfn t κ δ + D.bF t < r⁻¹ / 3 := by
  have h := chkB_sound good chkB_ok t0 (by rw [den_eq, show D.tE = 251024 from rfl]; push_cast; linarith) (κ := κ) (by rw [den_eq, show D.nA = 176016 from rfl]; push_cast; linarith)
    (by rw [den_eq, show D.nE = 427808 from rfl]; push_cast; linarith) (Real.neg_one_le_cos δ) (Real.cos_le_one δ) g
  rw [fn_eq] at h
  have := bd_lt (r := 3 * r) (by linarith) (by rw [mul_pow, hr]; ring) h
  rwa [mul_inv, mul_comm, ← div_eq_mul_inv] at this

theorem ineq1 (T0 : 0.3466 ≤ T) (T1 : T ≤ 0.6447) (κ0 : 1.1001 ≤ κ) (κ1 : κ ≤ 2.6738) (x1 : Real.cos δ ≤ -0.9221) : kcn T κ δ + (ψc T + ψn κ) < 0 := by
  have h := chk1_sound good chk1_ok (T := T) (κ := κ) (by rw [den_eq, show D.cA = 55456 from rfl]; push_cast; linarith)
    (by rw [den_eq, show D.cE = 103152 from rfl]; push_cast; linarith) (by rw [den_eq, show D.nA = 176016 from rfl]; push_cast; linarith)
    (by rw [den_eq, show D.nE = 427808 from rfl]; push_cast; linarith) (Real.neg_one_le_cos δ) (by rw [den_eq, show D.x1E = 12464 from rfl]; push_cast; linarith)
  rwa [cn_eq] at h

theorem ineq3 {T' : ℝ} (T0 : 0.3466 ≤ T) (TT : T ≤ T') (T1 : T' ≤ 0.6447) (x1 : Real.cos δ ≤ 0.0061) (r0 : 0 < r) (hr : r ^ 2 = r3 T T' (Real.cos δ))
    (g : 0 ≤ 1 - 1.1001 ^ 2 * (T ^ 2 + T' ^ 2) - Real.cos δ ^ 2 + 2 * Real.cos δ * (1.1001 ^ 2 * (T * T'))) : kcc T T' δ + (η T + η T') < r⁻¹ := by
  have h := chk3_sound good chk3_ok (by rw [den_eq, show D.cA = 55456 from rfl]; push_cast; linarith) TT
    (by rw [den_eq, show D.cE = 103152 from rfl]; push_cast; linarith) (Real.neg_one_le_cos δ) (by rw [den_eq, show D.xE = 160976 from rfl]; push_cast; linarith) (by
      rw [show D.k2N = 121022001 from rfl, show D.k2D = 100000000 from rfl]; push_cast; norm_num at g ⊢; linarith)
  rw [cc_eq] at h
  exact bd_lt r0 hr h

theorem ineq4 {κ' : ℝ} (κ0 : 1.1001 ≤ κ) (KK : κ ≤ κ') (κ1 : κ' ≤ 2.6738) (x1 : Real.cos δ ≤ 0.0061)
    (g : 0 ≤ 1 - 0.3466 ^ 2 * (κ ^ 2 + κ' ^ 2) - Real.cos δ ^ 2 + 2 * Real.cos δ * (0.3466 ^ 2 * (κ * κ'))) : knn κ κ' δ + (ξ κ + ξ κ') < 0 := by
  have h := chk4_sound good chk4_ok (by rw [den_eq, show D.nA = 176016 from rfl]; push_cast; linarith) KK
    (by rw [den_eq, show D.nE = 427808 from rfl]; push_cast; linarith) (Real.neg_one_le_cos δ) (by rw [den_eq, show D.xE = 160976 from rfl]; push_cast; linarith) (by
      rw [show D.t2N = 3003289 from rfl, show D.t2D = 25000000 from rfl]; push_cast; norm_num at g ⊢; linarith)
  rwa [nn_eq] at h

theorem ineq5 (T0 : 0.3466 ≤ T) (T1 : T ≤ 0.6447) (κ0 : 1.1001 ≤ κ) (hx : Real.cos δ = κ * T) (kx : κ * T ≤ 0.9268) (r0 : 0 < r) (hr : r ^ 2 = 4 * (T ^ 2 * iq T)) :
    kcn T κ δ + (1 / 4 * kcc T T 0 - (η T + 1 / 2 * ψc T)) + (1 / 4 * knn κ κ 0 - (ξ κ + 1 / 2 * ψn κ)) + (U / 6 - 15 / 6 * ζ) < r⁻¹ / 2 := by
  have h := chk5_sound good chk5_ok (t := T) (κ := κ) (by rw [den_eq, show D.cA = 55456 from rfl]; push_cast; linarith)
    (by rw [den_eq, show D.cE = 103152 from rfl]; push_cast; linarith) (by rw [den_eq, show D.nA = 176016 from rfl]; push_cast; linarith) (by linarith) (by decide)
    (by rw [show D.kxN = 2317 from rfl, show D.kxD = 2500 from rfl]; push_cast; linarith) (by decide)
  rw [mul_comm T κ, ← hx, cn_eq] at h
  have h := bd_lt (r := 2 * r) (by linarith) (by rw [mul_pow, hr]; ring) h
  have e1 : D.selfR D.sC D.eta D.psi (D.nC T) = 1 / 4 * kcc T T 0 - (η T + 1 / 2 * ψc T) := by rw [PData.selfR, sC_eq]; rfl
  have e2 : D.selfR D.sN D.xi D.psn (D.nN κ) = 1 / 4 * knn κ κ 0 - (ξ κ + 1 / 2 * ψn κ) := by rw [PData.selfR, sN_eq]; rfl
  have e3 : U / 6 - 15 / 6 * ζ ≤ (D.uN : ℝ) / D.uD := by
    rw [U, ζ, show D.S = 44 from rfl, show cert.ze = 270700923539751 from rfl, show D.uN = -1096350785932566150383 from rfl, show D.uD = 68719476736000000000 from rfl]
    push_cast; norm_num
  rw [e1, e2, mul_inv] at h
  linarith

end

/-! ### The sum -/

/-- **The energy bound.** `rff, rfc, rl, rcc, rcl` are the distances of the free points, the corners and the point `l`. -/
theorem pole_bound {F : Type} [Fintype F] [DecidableEq F] (hF : Fintype.card F = 15) (t φ : F → ℝ) (T ψ κ χ : Fin 3 → ℝ) (rff : F → F → ℝ) (rfc : F → Fin 3 → ℝ) (rl : F → ℝ)
    (rcc : Fin 3 → Fin 3 → ℝ) (rcl : Fin 3 → ℝ) (t0 : ∀ y, 0 ≤ t y) (t1 : ∀ y, t y ≤ 1.5689) (T0 : ∀ c, 0.3466 ≤ T c) (T1 : ∀ c, T c ≤ 0.6447)
    (κ0 : ∀ n, 1.1001 ≤ κ n) (κ1 : ∀ n, κ n ≤ 2.6738)
    (hff : ∀ y y', y ≠ y' → 0.655 ≤ rff y y' ∧ rff y y' ≤ 2 ∧ zz (t y) * zz (t y') + ss (t y) * ss (t y') * Real.cos (φ y - φ y') = 1 - rff y y' ^ 2 / 2)
    (hfc : ∀ y c, 0.655 ≤ rfc y c ∧ rfc y c ^ 2 = rA (t y) (T c) (Real.cos (φ y - ψ c))) (hl : ∀ y, 0 < rl y ∧ rl y ^ 2 = 4 * iq (t y))
    (hcc : ∀ c c', c ≠ c' → 0 < rcc c c' ∧ rcc c c' ^ 2 = r3 (T c) (T c') (Real.cos (ψ c - ψ c'))) (hcl : ∀ c, 0 < rcl c ∧ rcl c ^ 2 = 4 * (T c ^ 2 * iq (T c)))
    (below : ∀ y n, t y * Real.cos (φ y - χ n) ≤ κ n)
    (gc : ∀ c c', c ≠ c' → Real.cos (ψ c - ψ c') ≤ 0.0061 ∧ 0 ≤ 1 - 1.1001 ^ 2 * (T c ^ 2 + T c' ^ 2) - Real.cos (ψ c - ψ c') ^ 2 + 2 * Real.cos (ψ c - ψ c') * (1.1001 ^ 2 * (T c * T c')))
    (gn : ∀ n n', n ≠ n' → Real.cos (χ n - χ n') ≤ 0.0061 ∧ 0 ≤ 1 - 0.3466 ^ 2 * (κ n ^ 2 + κ n' ^ 2) - Real.cos (χ n - χ n') ^ 2 + 2 * Real.cos (χ n - χ n') * (0.3466 ^ 2 * (κ n * κ n')))
    (inc : ∀ n, (Real.cos (ψ n - χ n) = κ n * T n ∧ κ n * T n ≤ 0.9268) ∧ (Real.cos (ψ (n + 1) - χ n) = κ n * T (n + 1) ∧ κ n * T (n + 1) ≤ 0.9268))
    (opp : ∀ n, Real.cos (ψ (n + 2) - χ n) ≤ -0.9221) :
    2 * U < ∑ y, ∑ y', (if y = y' then 0 else (rff y y')⁻¹) + 2 * ∑ y, ∑ c, (rfc y c)⁻¹ + 2 * ∑ y, (rl y)⁻¹ +
      ∑ c, ∑ c', (if c = c' then 0 else (rcc c c')⁻¹) + 2 * ∑ c, (rcl c)⁻¹ := by
  -- the form
  have pos := form_nonneg (C := cert) (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := ok_spec; exact h) ok_spec.2.2.2.2.1 ok_spec.2.2.2.2.2.1 ok_spec.2.2.2.2.2.2.1
    t φ (fun c => D.nC (T c)) ψ (fun n => D.nN (κ n)) χ
  -- free points
  have s1 : ∑ y, ∑ y', cert.h (zz (t y) * zz (t y') + ss (t y) * ss (t y') * Real.cos (φ y - φ y')) ≤ ∑ y, ∑ y', (if y = y' then 0 else (rff y y')⁻¹) + 15 * cert.h 1 := by
    have e : (15 : ℝ) * cert.h 1 = ∑ y : F, ∑ y', if y = y' then cert.h 1 else 0 := by
      simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, hF, nsmul_eq_mul]; norm_num
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y' _ => ?_
    by_cases h : y = y'
    · subst h
      rw [if_pos rfl, if_pos rfl, sub_self, Real.cos_zero, zero_add]
      refine le_of_eq (congrArg _ ?_)
      have := zz_ss (t y); linarith
    · rw [if_neg h, if_neg h, add_zero]
      obtain ⟨h1, h2, h3⟩ := hff y y' h
      exact ineq2 h1 h2 h3
  have s2 : ∑ y, ∑ c, cert.Kf cert.gC (t y) (D.nC (T c)) (φ y - ψ c) + 3 * ∑ y, D.aF (t y) ≤ ∑ y, ∑ c, (rfc y c)⁻¹ := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h : ∑ c, (cert.Kf cert.gC (t y) (D.nC (T c)) (φ y - ψ c) + D.aF (t y)) ≤ ∑ c, (rfc y c)⁻¹ :=
      sum_le_sum fun c _ => (ineqA (t0 y) (t1 y) (T0 c) (T1 c) (hfc y c).1 (hfc y c).2).le
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact_mod_cast h
  have s3 : ∑ y, ∑ n, cert.Kf cert.gN (t y) (D.nN (κ n)) (φ y - χ n) + 3 * ∑ y, D.bF (t y) ≤ ∑ y, (rl y)⁻¹ := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h : ∑ n : Fin 3, (cert.Kf cert.gN (t y) (D.nN (κ n)) (φ y - χ n) + D.bF (t y)) ≤ ∑ n : Fin 3, (rl y)⁻¹ / 3 :=
      sum_le_sum fun n _ => (ineqB (t0 y) (t1 y) (κ0 n) (κ1 n) (below y n) (hl y).1 (hl y).2).le
    rw [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
    push_cast at h; linarith
  have s4 : 6 * ∑ y, D.aF (t y) + 6 * ∑ y, D.bF (t y) = 15 * (cert.h 1 + 2 * ζ) := by
    rw [← mul_add, ← sum_add_distrib, mul_sum, sum_congr rfl fun y _ => pot (t y), sum_const, card_univ, hF, nsmul_eq_mul]; norm_num
  -- corners and planes
  have symm3 : ∀ a b x : ℝ, r3 a b x = r3 b a x := fun a b x => by simp only [r3]; ring
  have gsymm : ∀ (k a b x : ℝ), 1 - k * (a ^ 2 + b ^ 2) - x ^ 2 + 2 * x * (k * (a * b)) = 1 - k * (b ^ 2 + a ^ 2) - x ^ 2 + 2 * x * (k * (b * a)) := fun k a b x => by ring
  have c3 : ∀ c c', c ≠ c' → kcc (T c) (T c') (ψ c - ψ c') + kcc (T c') (T c) (ψ c' - ψ c) + 2 * (η (T c) + η (T c')) ≤ 2 * (rcc c c')⁻¹ := by
    intro c c' h
    obtain ⟨g1, g2⟩ := gc c c' h
    obtain ⟨r0, hr⟩ := hcc c c' h
    have e : ψ c' - ψ c = -(ψ c - ψ c') := (neg_sub _ _).symm
    have ev : ∀ a b δ : ℝ, kcc a b (-δ) = kcc a b δ := by
      intro a b δ; simp only [kcc, Cert.Km, mul_neg, Real.cos_neg]
    have sw : ∀ a b δ : ℝ, kcc a b δ = kcc b a δ := by
      intro a b δ
      simp only [kcc, Cert.Km]
      refine sum_congr rfl fun k _ => ?_
      congr 1 <;> exact sum_congr rfl fun i _ => by ring
    rcases le_total (T c) (T c') with q | q
    · have a := ineq3 (T0 c) q (T1 c') g1 r0 hr g2
      rw [e, ev, sw (T c') (T c)]; linarith
    · have a := ineq3 (δ := ψ c - ψ c') (T0 c') q (T1 c) g1 r0 (hr.trans (symm3 _ _ _)) (by rw [gsymm]; exact g2)
      rw [e, ev, sw (T c) (T c')]; linarith
  have c4 : ∀ n n', n ≠ n' → knn (κ n) (κ n') (χ n - χ n') + knn (κ n') (κ n) (χ n' - χ n) + 2 * (ξ (κ n) + ξ (κ n')) ≤ 0 := by
    intro c c' h
    obtain ⟨g1, g2⟩ := gn c c' h
    have e : χ c' - χ c = -(χ c - χ c') := (neg_sub _ _).symm
    have ev : ∀ a b δ : ℝ, knn a b (-δ) = knn a b δ := by
      intro a b δ; simp only [knn, Cert.Km, mul_neg, Real.cos_neg]
    have sw : ∀ a b δ : ℝ, knn a b δ = knn b a δ := by
      intro a b δ
      simp only [knn, Cert.Km]
      refine sum_congr rfl fun k _ => ?_
      congr 1 <;> exact sum_congr rfl fun i _ => by ring
    rcases le_total (κ c) (κ c') with q | q
    · have a := ineq4 (κ0 c) q (κ1 c') g1 g2
      rw [e, ev, sw (κ c') (κ c)]; linarith
    · have a := ineq4 (δ := χ c - χ c') (κ0 c') q (κ1 c) g1 (by rw [gsymm]; exact g2)
      rw [e, ev, sw (κ c) (κ c')]; linarith
  have c1 : ∀ n, kcn (T (n + 2)) (κ n) (ψ (n + 2) - χ n) + (ψc (T (n + 2)) + ψn (κ n)) ≤ 0 := fun n => (ineq1 (T0 _) (T1 _) (κ0 n) (κ1 n) (opp n)).le
  have c5 : ∀ n, kcn (T n) (κ n) (ψ n - χ n) + (1 / 4 * kcc (T n) (T n) 0 - (η (T n) + 1 / 2 * ψc (T n))) + (1 / 4 * knn (κ n) (κ n) 0 - (ξ (κ n) + 1 / 2 * ψn (κ n))) +
      (U / 6 - 15 / 6 * ζ) < (rcl n)⁻¹ / 2 := fun n => ineq5 (T0 _) (T1 _) (κ0 n) (inc n).1.1 (inc n).1.2 (hcl n).1 (hcl n).2
  have c6 : ∀ n, kcn (T (n + 1)) (κ n) (ψ (n + 1) - χ n) + (1 / 4 * kcc (T (n + 1)) (T (n + 1)) 0 - (η (T (n + 1)) + 1 / 2 * ψc (T (n + 1)))) +
      (1 / 4 * knn (κ n) (κ n) 0 - (ξ (κ n) + 1 / 2 * ψn (κ n))) + (U / 6 - 15 / 6 * ζ) < (rcl (n + 1))⁻¹ / 2 :=
    fun n => ineq5 (T0 _) (T1 _) (κ0 n) (inc n).2.1 (inc n).2.2 (hcl _).1 (hcl _).2
  have rs : ∀ c c', c ≠ c' → rcc c c' = rcc c' c := by
    intro c c' h
    obtain ⟨a1, a2⟩ := hcc c c' h; obtain ⟨b1, b2⟩ := hcc c' c h.symm
    have e : Real.cos (ψ c' - ψ c) = Real.cos (ψ c - ψ c') := by rw [← Real.cos_neg, neg_sub]
    rw [e, symm3, ← a2] at b2
    exact ((pow_left_inj₀ b1.le a1.le two_ne_zero).mp b2).symm
  have e1 : ∑ c, ∑ c', cert.Km cert.gC cert.gC cert.exC cert.exC (D.nC (T c)) (D.nC (T c')) (ψ c - ψ c') = ∑ c, ∑ c', kcc (T c) (T c') (ψ c - ψ c') := rfl
  have e2 : ∑ c, ∑ n, cert.Km cert.gC cert.gN cert.exC cert.exN (D.nC (T c)) (D.nN (κ n)) (ψ c - χ n) = ∑ c, ∑ n, kcn (T c) (κ n) (ψ c - χ n) := rfl
  have e3 : ∑ n, ∑ n', cert.Km cert.gN cert.gN cert.exN cert.exN (D.nN (κ n)) (D.nN (κ n')) (χ n - χ n') = ∑ n, ∑ n', knn (κ n) (κ n') (χ n - χ n') := rfl
  rw [e1, e2, e3] at pos
  have a01 := c3 0 1 (by decide); have a02 := c3 0 2 (by decide); have a12 := c3 1 2 (by decide)
  have b01 := c4 0 1 (by decide); have b02 := c4 0 2 (by decide); have b12 := c4 1 2 (by decide)
  have o0 := c1 0; have o1 := c1 1; have o2 := c1 2
  have p0 := c5 0; have p1 := c5 1; have p2 := c5 2; have q0 := c6 0; have q1 := c6 1; have q2 := c6 2
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, sub_self] at pos s2 s3 o0 o1 o2 p0 p1 p2 q0 q1 q2 ⊢
  simp only [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide, if_true, if_false, rs 1 0 (by decide), rs 2 0 (by decide), rs 2 1 (by decide)]
  linarith

end N19.Pole
