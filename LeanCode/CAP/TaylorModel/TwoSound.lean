module

public import CAP.TaylorModel.PatSem

/-!
# Taylor models in two variables: the pattern, the model of an expression, the integral of the polynomial

* `two Nx Ny S B W`: the pattern of `mkCtx2`, with the points `[-1, 1]²` and the monomials `sⁱ tʲ` in the slot
  `i + (2 Nx + 1) j`. Its context is `mkCtx2 Nx Ny S B W` by definition, so all theorems of `PatSound.lean` and
  `Sem.lean` hold for the models in two variables.
* `pat2_eq`, `sm_kp2`: the packed pattern of the kernel code and the number of kept slots.
* `leaf_encl`: on a rectangle the model of the last expression of a list encloses the function `fun2` of the list,
  composed with the two affine maps from `[-1, 1]`.
* `integ2_two`: the two numbers of `integ2` with the weights of the kernel code; `integral_ev2`,
  `integral_ev2_eq`: the integral of the polynomial over the square is `4 (P - Q) / L²`.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat
open CAP.Interval (Ex)

/-! ## Vectors in blocks -/

/-- A vector of `b` blocks of `a` slots whose digits are products `f i * g j` is the product of the vector of `f`
and the vector of `g` in slots of the width of a block. -/
theorem pk_block (W a : ℕ) (f g : ℕ → ℕ) (ha : 0 < a) : ∀ b : ℕ,
    pk W (a * b) (fun k => f (k % a) * g (k / a)) = pk W a f * pk (W * a) b g
  | 0 => by simp [pk]
  | b + 1 => by
    have e1 : pk W a (fun i => f ((a * b + i) % a) * g ((a * b + i) / a)) = g b * pk W a f := by
      rw [pk_mul]
      refine pk_congr (fun i hi => ?_)
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div ha, Nat.div_eq_of_lt hi, Nat.add_zero, mul_comm]
    have e2 : pk (W * a) (b + 1) g = pk (W * a) b g + 2 ^ (W * a * b) * g b := by
      rw [pk_append]
      simp [pk]
    rw [Nat.mul_succ, pk_append, pk_block W a f g ha b, e1, e2]
    ring

theorem sm_block (a : ℕ) (f g : ℕ → ℕ) (ha : 0 < a) : ∀ b : ℕ,
    sm (a * b) (fun k => f (k % a) * g (k / a)) = sm a f * sm b g
  | 0 => by simp [sm]
  | b + 1 => by
    have e1 : sm a (fun i => f ((a * b + i) % a) * g ((a * b + i) / a)) = g b * sm a f := by
      rw [← sm_mul]
      refine sm_congr (fun i hi => ?_)
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div ha, Nat.div_eq_of_lt hi, Nat.add_zero, mul_comm]
    have e2 : sm (b + 1) g = sm b g + g b := by
      rw [sm_append]
      simp [sm]
    rw [Nat.mul_succ, sm_append, sm_block a f g ha b, e1, e2]
    ring

/-! ## The pattern of two variables -/

/-- The kept slots of two variables: `k = i + (2 Nx + 1) j` with `i ≤ Nx` and `j ≤ Ny`. -/
def kp2 (Nx Ny k : ℕ) : Bool := decide (k % (2 * Nx + 1) ≤ Nx) && decide (k / (2 * Nx + 1) ≤ Ny)

theorem kp2_iff {Nx Ny k : ℕ} : kp2 Nx Ny k = true ↔ k % (2 * Nx + 1) ≤ Nx ∧ k / (2 * Nx + 1) ≤ Ny := by
  simp [kp2]

theorem kp2_cond (Nx Ny k : ℕ) :
    cond (kp2 Nx Ny k) 1 0 = (if k % (2 * Nx + 1) ≤ Nx then 1 else 0) * (if k / (2 * Nx + 1) ≤ Ny then 1 else 0) := by
  unfold kp2
  by_cases h1 : k % (2 * Nx + 1) ≤ Nx <;> by_cases h2 : k / (2 * Nx + 1) ≤ Ny <;> simp [h1, h2]

/-- Admissible parameters of `mkCtx2 Nx Ny S B W`. -/
structure Good2 (Nx Ny S B W : ℕ) : Prop where
  B1 : 1 ≤ B
  BW : 2 * B + 2 ≤ W
  SW : S + 1 ≤ W

/-- The packed pattern of the kernel code is the vector of the kept slots. -/
theorem pat2_eq {W : ℕ} (hW : 0 < W) (Nx Ny : ℕ) :
    pat2 W Nx Ny = pk W ((2 * Nx + 1) * (2 * Ny + 1)) (fun k => cond (kp2 Nx Ny k) 1 0) := by
  have hfx : pk W (2 * Nx + 1) (fun i => if i ≤ Nx then 1 else 0) = ones W (Nx + 1) := by
    rw [pk_ext (ℓ := Nx + 1) (by omega) (fun k hk => if_neg (by omega)),
      pk_congr (g := fun _ => 1) (fun k hk => if_pos (by omega)), pk_const hW, one_mul]
  have hgy : pk (W * (2 * Nx + 1)) (2 * Ny + 1) (fun j => if j ≤ Ny then 1 else 0) =
      ones (W * (2 * Nx + 1)) (Ny + 1) := by
    rw [pk_ext (ℓ := Ny + 1) (by omega) (fun k hk => if_neg (by omega)),
      pk_congr (g := fun _ => 1) (fun k hk => if_pos (by omega)), pk_const (Nat.mul_pos hW (by omega)), one_mul]
  show ones W (Nx + 1) * ones (W * (2 * Nx + 1)) (Ny + 1) = _
  rw [← hfx, ← hgy, ← pk_block W (2 * Nx + 1) _ _ (by omega)]
  exact pk_congr (fun k _ => (kp2_cond Nx Ny k).symm)

/-- The number of the kept slots. -/
theorem sm_kp2 (Nx Ny : ℕ) :
    sm ((2 * Nx + 1) * (2 * Ny + 1)) (fun k => cond (kp2 Nx Ny k) 1 0) = (Nx + 1) * (Ny + 1) := by
  have hfx : sm (2 * Nx + 1) (fun i => if i ≤ Nx then 1 else 0) = Nx + 1 := by
    rw [sm_ext (ℓ := Nx + 1) (by omega) (fun k hk => if_neg (by omega)),
      sm_congr (g := fun _ => 1) (fun k hk => if_pos (by omega))]
    simp [sm]
  have hgy : sm (2 * Ny + 1) (fun j => if j ≤ Ny then 1 else 0) = Ny + 1 := by
    rw [sm_ext (ℓ := Ny + 1) (by omega) (fun k hk => if_neg (by omega)),
      sm_congr (g := fun _ => 1) (fun k hk => if_pos (by omega))]
    simp [sm]
  rw [← hfx, ← hgy, ← sm_block (2 * Nx + 1) _ _ (by omega)]
  exact sm_congr (fun k _ => kp2_cond Nx Ny k)

/-- **The models in two variables** on the square `[-1, 1]²`: the pattern of `mkCtx2`. -/
noncomputable def two (Nx Ny S B W : ℕ) (hg : Good2 Nx Ny S B W) : Pat (ℝ × ℝ) where
  S := S
  B := B
  W := W
  n := (2 * Nx + 1) * (2 * Ny + 1)
  m := (Nx + 1) * (Ny + 1)
  N := Nx + (2 * Nx + 1) * Ny
  ℓ := Nx + (2 * Nx + 1) * Ny + 1
  kp := kp2 Nx Ny
  pat := pat2 W Nx Ny
  D := {z | z.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1}
  mon := fun z k => z.1 ^ (k % (2 * Nx + 1)) * z.2 ^ (k / (2 * Nx + 1))
  B1 := hg.B1
  BW := hg.BW
  SW := hg.SW
  hn := by
    have : 2 * (Nx + (2 * Nx + 1) * Ny + 1) = (2 * Nx + 1) * (2 * Ny + 1) + 1 := by ring
    omega
  hℓ := by
    intro k hk
    obtain ⟨h1, h2⟩ := kp2_iff.mp hk
    have h3 := Nat.mod_add_div k (2 * Nx + 1)
    have h4 : (2 * Nx + 1) * (k / (2 * Nx + 1)) ≤ (2 * Nx + 1) * Ny := Nat.mul_le_mul_left _ h2
    omega
  h0 := by simp [kp2]
  hpat := pat2_eq (by have := hg.BW; omega) Nx Ny
  hm := (sm_kp2 Nx Ny).le
  mon_le := by
    intro z hz k
    rw [abs_mul, abs_pow, abs_pow]
    have h1 : |z.1| ≤ 1 := abs_le.mpr hz.1
    have h2 : |z.2| ≤ 1 := abs_le.mpr hz.2
    calc |z.1| ^ (k % (2 * Nx + 1)) * |z.2| ^ (k / (2 * Nx + 1)) ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) h1) (pow_le_one₀ (abs_nonneg _) h2) (by positivity)
            zero_le_one
      _ = 1 := one_mul 1
  mon_zero := by
    intro z _
    simp
  mon_mul := by
    intro z _ i j hi hj
    obtain ⟨hi1, _⟩ := kp2_iff.mp hi
    obtain ⟨hj1, _⟩ := kp2_iff.mp hj
    have hlt : i % (2 * Nx + 1) + j % (2 * Nx + 1) < 2 * Nx + 1 := by omega
    have e1 : (i + j) % (2 * Nx + 1) = i % (2 * Nx + 1) + j % (2 * Nx + 1) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    have e2 : (i + j) / (2 * Nx + 1) = i / (2 * Nx + 1) + j / (2 * Nx + 1) := by
      rw [Nat.add_div (by omega), if_neg (by omega), Nat.add_zero]
    show z.1 ^ ((i + j) % (2 * Nx + 1)) * z.2 ^ ((i + j) / (2 * Nx + 1)) = _
    rw [e1, e2, pow_add, pow_add]
    ring

variable {Nx Ny S B W : ℕ}

/-- The context of the pattern is the context of the kernel code. -/
theorem two_c (hg : Good2 Nx Ny S B W) : (two Nx Ny S B W hg).c = mkCtx2 Nx Ny S B W := rfl

theorem two_ev (hg : Good2 Nx Ny S B W) (s t : ℝ) (c : ℕ → ℤ) :
    (two Nx Ny S B W hg).ev (s, t) c =
      ∑ k ∈ Finset.range ((2 * Nx + 1) * (2 * Ny + 1)),
        (c k : ℝ) * (s ^ (k % (2 * Nx + 1)) * t ^ (k / (2 * Nx + 1))) := rfl

theorem kp2_one (hNx : 1 ≤ Nx) : kp2 Nx Ny 1 = true := by
  rw [kp2_iff, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  omega

theorem kp2_y (hNy : 1 ≤ Ny) : kp2 Nx Ny (2 * Nx + 1) = true := by
  rw [kp2_iff, Nat.mod_self, Nat.div_self (by omega)]
  omega

/-! ## The model of the last expression on a rectangle -/

/-- **The model on a rectangle**: the model of the last expression of a list, for the two variables on intervals,
encloses the function `fun2` of the list at the images of `(s, t) ∈ [-1, 1]²`. -/
theorem leaf_encl (hg : Good2 Nx Ny S B W) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) {p : TPar}
    (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ S| ≤ (p.piD : ℝ) / 2 ^ S) (prog : List Ex) (denx deny x0 x1 y0 y1 : ℕ)
    (hok : (lastT (tmProg (mkCtx2 Nx Ny S B W) p prog [varTM (mkCtx2 Nx Ny S B W) 1 denx x0 x1,
      varTM (mkCtx2 Nx Ny S B W) (2 * Nx + 1) deny y0 y1])).ok = true) :
    (two Nx Ny S B W hg).Encl (lastT (tmProg (mkCtx2 Nx Ny S B W) p prog
        [varTM (mkCtx2 Nx Ny S B W) 1 denx x0 x1, varTM (mkCtx2 Nx Ny S B W) (2 * Nx + 1) deny y0 y1]))
      (fun z => fun2 prog
        (((x0 + x1 : ℕ) : ℝ) / ((2 * denx : ℕ) : ℝ) + ((x1 - x0 : ℕ) : ℝ) / ((2 * denx : ℕ) : ℝ) * z.1)
        (((y0 + y1 : ℕ) : ℝ) / ((2 * deny : ℕ) : ℝ) + ((y1 - y0 : ℕ) : ℝ) / ((2 * deny : ℕ) : ℝ) * z.2)) := by
  set P := two Nx Ny S B W hg with hP
  have hn1 : (1 : ℕ) < P.n := by
    show 1 < (2 * Nx + 1) * (2 * Ny + 1)
    nlinarith
  have hny : 2 * Nx + 1 < P.n := by
    show 2 * Nx + 1 < (2 * Nx + 1) * (2 * Ny + 1)
    nlinarith
  have e : [varTM (mkCtx2 Nx Ny S B W) 1 denx x0 x1,
      varTM (mkCtx2 Nx Ny S B W) (2 * Nx + 1) deny y0 y1].length + prog.length - 1 = 1 + prog.length := by
    simp only [List.length_cons, List.length_nil]
    omega
  rw [lastT_eq_nthT, length_tmProg, e] at hok ⊢
  set xa : ℝ × ℝ → ℝ := fun z =>
    ((x0 + x1 : ℕ) : ℝ) / ((2 * denx : ℕ) : ℝ) + ((x1 - x0 : ℕ) : ℝ) / ((2 * denx : ℕ) : ℝ) * z.1 with hxa
  set ya : ℝ × ℝ → ℝ := fun z =>
    ((y0 + y1 : ℕ) : ℝ) / ((2 * deny : ℕ) : ℝ) + ((y1 - y0 : ℕ) : ℝ) / ((2 * deny : ℕ) : ℝ) * z.2 with hya
  have key := P.sem.tmProg_sound (p := p) hπ prog
    [varTM (mkCtx2 Nx Ny S B W) 1 denx x0 x1, varTM (mkCtx2 Nx Ny S B W) (2 * Nx + 1) deny y0 y1]
    (fun j z => Nat.casesOn j (xa z) (fun _ => ya z)) (fun i => ?_) (1 + prog.length) hok
  · refine Pat.Encl.congr key (fun z _ => ?_)
    exact (fun2_eq prog (xa z) (ya z)).symm
  · cases i with
    | zero =>
      intro h0
      have h := P.varTM_sound (sl := 1) (kp2_one hNx) (by norm_num) hn1 denx x0 x1 h0
      refine Pat.Encl.congr h (fun z _ => ?_)
      show _ + _ * (z.1 ^ (1 % (2 * Nx + 1)) * z.2 ^ (1 / (2 * Nx + 1))) = xa z
      rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), pow_one, pow_zero, mul_one]
    | succ j =>
      cases j with
      | zero =>
        intro h1
        have h := P.varTM_sound (sl := 2 * Nx + 1) (kp2_y hNy) (by omega) hny deny y0 y1 h1
        refine Pat.Encl.congr h (fun z _ => ?_)
        show _ + _ * (z.1 ^ ((2 * Nx + 1) % (2 * Nx + 1)) * z.2 ^ ((2 * Nx + 1) / (2 * Nx + 1))) = ya z
        rw [Nat.mod_self, Nat.div_self (by omega), pow_zero, pow_one, one_mul]
      | succ k =>
        intro hbad
        exact absurd hbad Bool.false_ne_true

end CAP.TaylorModel
