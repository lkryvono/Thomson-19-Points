module

public import CAP.Face.PieceKernel
public import CAP.Face.SideMain

/-! # The harmonic part of a certificate: rows of the matrices `Λ Λᵀ` -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] pk

theorem lw_eq (T i : ℕ) : lw T i = dg W T i := by
  show (T >>> (64 * i)) % W = _
  unfold dg; rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

/-- the entry of a column, without the offset -/
def lam (C i : ℕ) : ℤ := (lw C i : ℤ) - 8192
/-- the entry `i, j` of `∑_r C_r C_rᵀ` -/
def gm (l : List ℕ) (i j : ℕ) : ℤ := (l.map fun C => lam C i * lam C j).sum

/-- columns with 19 lanes and entries below `2^14`, at most 32 of them -/
def ColOK (n : ℕ) (l : List ℕ) : Prop := l.length ≤ 32 ∧ ∀ C ∈ l, C < W ^ n ∧ ∀ i < n, lw C i < 16384

theorem colS_sound {i : ℕ} {f : ℕ → ℕ → ℕ → Bool} : ∀ {l : List ℕ} {s t k : ℕ}, colS i f l s t k = true →
    f (s + (l.map fun C => lw C i * C).sum) (t + (l.map fun C => lw C i).sum) (k + l.length) = true := by
  intro l
  induction l with
  | nil => intro s t k h; exact h
  | cons C l ih =>
    intro s t k h
    have h : frc (lw C i) (fun x => frc (s + x * C) fun s' => frc (t + x) fun t' => frc (k + 1) fun n' => colS i f l s' t' n') = true := h
    simp only [frc_eq] at h
    have := ih h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rwa [show s + (lw C i * C + _) = s + lw C i * C + _ from (add_assoc ..).symm, show t + (lw C i + _) = t + lw C i + _ from (add_assoc ..).symm,
      show k + (l.length + 1) = k + 1 + l.length by ring]

theorem sum_pk {n : ℕ} : ∀ {l : List ℕ} (w : ℕ → ℕ), (∀ C ∈ l, C < W ^ n) →
    (l.map fun C => w C * C).sum = pk W n fun j => (l.map fun C => w C * lw C j).sum := by
  intro l
  induction l with
  | nil => intro w _; simp only [List.map_nil, List.sum_nil, pk_zero]
  | cons C l ih =>
    intro w h
    simp only [List.map_cons, List.sum_cons]
    rw [ih w fun x hx => h x (by simp [hx]), ← pk_add, ← pk_mul]
    congr 2
    rw [show lw C = dg W C from funext fun j => by rw [lw_eq], pk_dg (h C (by simp))]

theorem sum_le {n : ℕ} {l : List ℕ} (h : ColOK n l) {i j : ℕ} (hi : i < n) (hj : j < n) : (l.map fun C => lw C i * lw C j).sum ≤ 8589934592 := by
  have : (l.map fun C => lw C i * lw C j).sum ≤ l.length * 268435456 := by
    have h2 := h.2
    clear h
    induction l with
    | nil => simp
    | cons C l ih =>
      have c := h2 C (by simp)
      have m := Nat.mul_le_mul (c.2 i hi).le (c.2 j hj).le
      have := ih fun x hx => h2 x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [add_mul]; omega
  exact this.trans (Nat.mul_le_mul_right 268435456 h.1)

theorem sum_int (l : List ℕ) (i j : ℕ) : (((l.map fun C => lw C i * lw C j).sum + l.length * 67108864 : ℕ) : ℤ) -
    ((8192 * (l.map fun C => lw C i).sum + 8192 * (l.map fun C => lw C j).sum : ℕ) : ℤ) = gm l i j := by
  unfold gm
  induction l with
  | nil => simp
  | cons C l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [← ih]; unfold lam; push_cast; ring

/-- further terms of a point: rows with entries below `2^30` -/
def AdOK (n : ℕ) (ad : List (ℕ × ℕ)) : Prop := ∀ x ∈ ad, x.1 < W ^ n ∧ ∀ j < n, lw x.1 j < 1073741824

/-- What a row says: the coefficient of a degree at the pair `i, j` is `P_j - (q_i + q_j)`. -/
def RowP (n i : ℕ) (La : List (List ℕ)) (ad r : List (ℕ × ℕ)) : Prop := r.length = La.length ∧ ∀ l < La.length,
  (∀ j < n, lw (r.getD l (0, 0)).1 j = ((La.getD l []).map fun C => lw C i * lw C j).sum + (La.getD l []).length * 67108864 + lw (ad.getD l (0, 0)).1 j) ∧
    (r.getD l (0, 0)).2 = 8192 * ((La.getD l []).map fun C => lw C i).sum + (ad.getD l (0, 0)).2

theorem lw_zero (j : ℕ) : lw 0 j = 0 := by rw [lw_eq]; unfold dg; simp
theorem headD_ok {n : ℕ} {ad : List (ℕ × ℕ)} (h : AdOK n ad) : (ad.headD (0, 0)).1 < W ^ n ∧ ∀ j < n, lw (ad.headD (0, 0)).1 j < 1073741824 := by
  cases ad with
  | nil => exact ⟨Nat.pow_pos (by norm_num), fun j _ => by rw [show (List.headD ([] : List (ℕ × ℕ)) (0, 0)).1 = 0 from rfl, lw_zero]; norm_num⟩
  | cons x ad => exact h x (by simp)
theorem getD_tail (ad : List (ℕ × ℕ)) (k : ℕ) : ad.tail.getD k (0, 0) = ad.getD (k + 1) (0, 0) := by cases ad <;> simp
theorem getD_head (ad : List (ℕ × ℕ)) : ad.getD 0 (0, 0) = ad.headD (0, 0) := by cases ad <;> simp

theorem rowS_sound {n O i : ℕ} (hO : O = pk W n fun _ => 1) (hi : i < n) : ∀ {La : List (List ℕ)} {ad : List (ℕ × ℕ)} {f : List (ℕ × ℕ) → Bool},
    (∀ l ∈ La, ColOK n l) → AdOK n ad → rowS O i La ad f = true → ∃ r, f r = true ∧ RowP n i La ad r := by
  intro La
  induction La with
  | nil => intro ad f _ _ h; exact ⟨[], h, rfl, fun l hl => by simp at hl⟩
  | cons l La ih =>
    intro ad f h ha H
    have H : colS i (fun s t n => frc (s + ((n * 67108864) * O + (ad.headD (0, 0)).1)) fun P => frc (8192 * t + (ad.headD (0, 0)).2) fun q =>
      rowS O i La ad.tail fun r => f ((P, q) :: r)) l 0 0 0 = true := H
    have H := colS_sound H
    simp only [zero_add, frc_eq] at H
    obtain ⟨r, h1, h2, h3⟩ := ih (fun x hx => h x (by simp [hx])) (fun x hx => ha x (List.mem_of_mem_tail hx)) H
    refine ⟨_, h1, by simp [h2], fun k hk => ?_⟩
    cases k with
    | succ k => simpa [getD_tail] using h3 k (by simpa using hk)
    | zero =>
      have c := h l (by simp)
      obtain ⟨a1, a2⟩ := headD_ok ha
      rw [getD_head ad]
      simp only [List.getD_cons_zero]
      refine ⟨fun j hj => ?_, trivial⟩
      have ea : (ad.headD (0, 0)).1 = pk W n (lw (ad.headD (0, 0)).1) := by
        rw [show lw (ad.headD (0, 0)).1 = dg W (ad.headD (0, 0)).1 from funext fun j => by rw [lw_eq], pk_dg a1]
      rw [sum_pk (n := n) (fun C => lw C i) fun C hC => (c.2 C hC).1, hO, pk_mul]
      nth_rewrite 1 [ea]
      rw [pk_add, pk_add, lw_eq, dg_pk (fun j hj => ?_) hj]
      · simp only [mul_one]; ring
      · have := sum_le c hi hj
        have := c.1
        have := a2 j hj
        simp only [mul_one]; omega

theorem rowsS_sound {n N O : ℕ} (hO : O = pk W N fun _ => 1) {La : List (List ℕ)} (h : ∀ l ∈ La, ColOK N l) {Ad : List (List (ℕ × ℕ))}
    (hA : ∀ ad ∈ Ad, AdOK N ad) : ∀ {f : List (List (ℕ × ℕ)) → Bool}, n ≤ N →
    rowsS O La Ad n f = true → ∃ R, f R = true ∧ R.length = n ∧ ∀ i < n, RowP N i La (Ad.getD i []) (rowAt R i) := by
  induction n with
  | zero => intro f _ H; exact ⟨[], H, rfl, fun i hi => by omega⟩
  | succ n ih =>
    intro f hn H
    have H : rowS O n La (Ad.getD n []) (fun r => rowsS O La Ad n fun R => f (R ++ [r])) = true := H
    have an : AdOK N (Ad.getD n []) := by
      rcases lt_or_ge n Ad.length with k | k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k]; exact hA _ (List.getElem_mem k)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none k]; intro x hx; simp at hx
    obtain ⟨r, H, hr⟩ := rowS_sound hO (by omega) h an H
    obtain ⟨R, h1, h2, h3⟩ := ih (by omega) H
    refine ⟨_, h1, by simp [h2], fun i hi => ?_⟩
    unfold rowAt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]; exact h3 i h
    · rw [List.getD_append_right _ _ _ _ (by omega), h2, Nat.sub_self]; exact hr
end CAP.Face
