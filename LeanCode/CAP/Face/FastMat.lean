module

public import CAP.Face.FastLane

/-! # The matrices of the fast test -/

@[expose] public noncomputable section
namespace CAP.Face
open K

local notation "W" => (18446744073709551616 : ℕ)
attribute [local irreducible] pk

theorem and_ble {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- the entry `i` of a column without the offset -/
def lamF (C i : ℕ) : ℤ := (colE C i : ℤ) - 8192
/-- the entry `i, j` of `∑ C Cᵀ` -/
def gmF (l : List ℕ) (i j : ℕ) : ℤ := (l.map fun C => lamF C i * lamF C j).sum

section
variable {c : Mc} (P : McP c)
include P

theorem sumC_sound {f : ℕ → ℕ → ℕ → Bool} : ∀ {l : List ℕ} {p q : ℕ → ℕ → ℕ} {n : ℕ}, sumC c f l (mt p) (pk W 19 (q 0)) n = true →
    f (mt fun i j => p i j + (l.map fun C => colE C i * cut (colE C) j).sum) (pk W 19 fun i => q 0 i + (l.map fun C => colE C i).sum) (n + l.length) = true := by
  intro l
  induction l with
  | nil => intro p q n h; have h : f (mt p) (pk W 19 (q 0)) n = true := h; simpa using h
  | cons C l ih =>
    intro p q n h
    have h : frc (ex c C) (fun v => sumC c f l (mt p + spr c v * v) (pk W 19 (q 0) + v) (n + 1)) = true := h
    rw [frc_eq, ex_eq P, spr_mul P (fun i _ => (colE_lt C i).trans (by norm_num)), mt_add, pk_add] at h
    have := ih (p := fun i j => p i j + colE C i * cut (colE C) j) (q := fun _ i => q 0 i + colE C i) h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    convert this using 2
    · exact congrArg mt (funext fun i => funext fun j => (add_assoc ..).symm)
    · exact congrArg (pk W 19) (funext fun i => (add_assoc ..).symm)
    · ring

omit P in
theorem gmF_eq (l : List ℕ) (i j : ℕ) : (((l.map fun C => colE C i * colE C j).sum + l.length * 67108864 : ℕ) : ℤ) -
    ((8192 * ((l.map fun C => colE C i).sum + (l.map fun C => colE C j).sum) : ℕ) : ℤ) = gmF l i j := by
  unfold gmF
  induction l with
  | nil => simp
  | cons C l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [← ih]; unfold lamF; push_cast; ring
omit P in
theorem sum_le1 {l : List ℕ} (h : l.length ≤ 65536) (i : ℕ) : (l.map fun C => colE C i).sum ≤ 4294967296 := by
  have : (l.map fun C => colE C i).sum ≤ l.length * 65536 := by
    clear h
    induction l with
    | nil => simp
    | cons C l ih => have := colE_lt C i; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega
omit P in
theorem sum_le2 {l : List ℕ} (h : l.length ≤ 65536) (i j : ℕ) : (l.map fun C => colE C i * cut (colE C) j).sum ≤ 281474976710656 := by
  have : (l.map fun C => colE C i * cut (colE C) j).sum ≤ l.length * 4294967296 := by
    clear h
    induction l with
    | nil => simp
    | cons C l ih =>
      have a := colE_lt C i
      have b : cut (colE C) j ≤ 65536 := by unfold cut; split_ifs; exacts [(colE_lt C j).le, by norm_num]
      have := Nat.mul_le_mul a.le b
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

/-- **What the matrix of a degree says**: `σ` are the entries with the offset `o'`. -/
theorem matS_sound {o' : ℕ} (ho : o' < 1073741824) {a b : ℕ → ℕ → ℕ} (ha : ∀ i j, a i j < 4398046511104) (hb : ∀ i j, b i j < 4398046511104)
    (a0 : ∀ i, a i 19 = 0) (b0 : ∀ i, b i 19 = 0) {l : List ℕ} {f : ℕ → Bool} (h : matS c (9223372036854775808 + o') (mt a) (mt b) l f = true) :
    ∃ σ : ℕ → ℕ → ℕ, f (mt σ) = true ∧ (∀ i, σ i 19 = 0) ∧ (∀ i j, σ i j < 1125899906842624) ∧
      ∀ i < 19, ∀ j < 19, (σ i j : ℤ) = gmF l i j + o' + a i j - b i j ∧ (i ≠ j → σ i j < 268435456) := by
  unfold matS at h
  have key : ∀ F : ℕ → ℕ → ℕ → Bool, sumC c F l 0 0 0 = true → F (mt fun i j => (l.map fun C => colE C i * cut (colE C) j).sum) (pk W 19 fun i => (l.map fun C => colE C i).sum) l.length = true := by
    intro F h
    have := sumC_sound P (f := F) (l := l) (p := fun _ _ => 0) (q := fun _ _ => 0) (n := 0) (by rw [mt_zero, pk_zero]; exact h)
    simpa only [zero_add] using this
  have h := key _ h
  simp only [Bool.and_eq_true, frc_eq] at h
  obtain ⟨n1, h1, h2⟩ := h
  have n1 := and_ble.mp n1
  set q : ℕ → ℕ := fun i => (l.map fun C => colE C i).sum with qd
  set p : ℕ → ℕ → ℕ := fun i j => (l.map fun C => colE C i * cut (colE C) j).sum with pd
  have q1 : ∀ i, q i ≤ 4294967296 := fun i => sum_le1 n1 i
  have p1 : ∀ i j, p i j ≤ 281474976710656 := fun i j => sum_le2 n1 i j
  -- the two parts of the difference
  let x : ℕ → ℕ → ℕ := fun i j => p i j + (cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) j + a i j)
  let y : ℕ → ℕ → ℕ := fun i j => 8192 * (q i * cut (fun _ => 1) j + cut q j) + b i j
  have eS : (mt p + ((l.length * 67108864 + (9223372036854775808 + o')) * c.OO + mt a)) - (8192 * (spr c (pk W 19 q) * c.O1 + pk W 19 q * c.Oc) + mt b) = mt fun i j => x i j - y i j := by
    have e1 : (l.length * 67108864 + (9223372036854775808 + o')) * c.OO = mt fun _ j => cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) j := by
      rw [OO_eq P, mt_mul]; exact mt_congr fun i _ j _ => by unfold cut; split_ifs <;> simp
    have e2 : spr c (pk W 19 q) * c.O1 = mt fun i j => q i * cut (fun _ => 1) j := by
      rw [P.O1, spr_mul P fun i _ => lt_of_le_of_lt (q1 i) (by norm_num)]
    have e3 : pk W 19 q * c.Oc = mt fun _ j => cut q j := by
      rw [P.Oc, mul_comm, pk_cut W 20 q (by norm_num), mt_outer]; exact mt_congr fun i _ j _ => one_mul _
    rw [e1, e2, e3, mt_add, mt_add, mt_add, mt_mul, mt_add, mt_sub]
    intro i _ j hj
    show 8192 * (q i * cut (fun _ => 1) j + cut q j) + b i j ≤ p i j + (cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) j + a i j)
    by_cases c1 : j < 19
    · rw [cut_lt c1, cut_lt c1, cut_lt c1]
      have := q1 i; have := q1 j; have := hb i j; omega
    · rw [cut_ge c1, cut_ge c1, show j = 19 by omega, b0]; omega
  have h1 : allB ((mt p + ((l.length * 67108864 + (9223372036854775808 + o')) * c.OO + mt a)) - (8192 * (spr c (pk W 19 q) * c.O1 + pk W 19 q * c.Oc) + mt b)) c.HH = true := h1
  have h2 := h2
  have xl : ∀ i j, x i j < W := fun i j => by
    show p i j + (cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) j + a i j) < W
    have := p1 i j; have := ha i j
    by_cases c1 : j < 19
    · rw [cut_lt c1]; omega
    · rw [cut_ge c1]; omega
  rw [eS, HH_eq P, allB_iff] at h1
  have T := and_lanes (w := 64) (n := 380) (f := fun t => x (t / 20) (t % 20) - y (t / 20) (t % 20)) (h := fun t => cut (fun _ => 9223372036854775808) (t % 20))
    (fun t _ => lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num; exact xl _ _)) (fun t _ => by unfold cut; split_ifs <;> norm_num) (by norm_num; exact h1)
  have T' : ∀ i < 19, ∀ j < 19, 9223372036854775808 ≤ x i j - y i j := fun i hi j hj => by
    have := T (20 * i + j) (by omega)
    simp only [show (20 * i + j) / 20 = i by omega, show (20 * i + j) % 20 = j by omega, cut_lt hj] at this
    rw [← this]; exact Nat.and_le_left
  have y0 : ∀ i, y i 19 = 0 := fun i => by show 8192 * (q i * cut (fun _ => 1) 19 + cut q 19) + b i 19 = 0; rw [cut_ge (by norm_num), cut_ge (by norm_num), b0]; omega
  have x0 : ∀ i, x i 19 = 0 := fun i => by
    show p i 19 + (cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) 19 + a i 19) = 0
    rw [cut_ge (by norm_num), a0]
    have : p i 19 = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨C, -, rfl⟩ := List.mem_map.mp hx
      rw [cut_ge (by norm_num), mul_zero]
    omega
  let σ : ℕ → ℕ → ℕ := fun i j => x i j - y i j - cut (fun _ => 9223372036854775808) j
  have eT : (mt fun i j => x i j - y i j) - c.HH = mt σ := by
    rw [HH_eq P, mt_sub]
    intro i hi j hj
    by_cases c1 : j < 19
    · rw [cut_lt c1]; exact T' i hi j c1
    · rw [cut_ge c1]; exact Nat.zero_le _
  have h2 : noB ((mt p + ((l.length * 67108864 + (9223372036854775808 + o')) * c.OO + mt a)) - (8192 * (spr c (pk W 19 q) * c.O1 + pk W 19 q * c.Oc) + mt b) - c.HH) c.Mh = true ∧
      f ((mt p + ((l.length * 67108864 + (9223372036854775808 + o')) * c.OO + mt a)) - (8192 * (spr c (pk W 19 q) * c.O1 + pk W 19 q * c.Oc) + mt b) - c.HH) = true := h2
  rw [eS, eT, noB_iff, P.Mh] at h2
  have sl : ∀ i j, σ i j < 1125899906842624 := fun i j => by
    show x i j - y i j - cut (fun _ => 9223372036854775808) j < _
    have e : x i j = p i j + (cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) j + a i j) := rfl
    have := p1 i j; have := ha i j
    by_cases c1 : j < 19
    · rw [cut_lt c1] at e ⊢; omega
    · rw [cut_ge c1] at e ⊢; omega
  have M := zero_lanes (w := 64) (n := 380) (f := fun t => σ (t / 20) (t % 20)) (h := fun t => if t / 20 ≠ t % 20 ∧ t % 20 < 19 then 2 ^ 64 - 2 ^ 28 else 0)
    (fun t _ => (sl _ _).trans (by norm_num)) (fun t _ => by split_ifs <;> norm_num) (by norm_num; exact h2.1)
  refine ⟨σ, h2.2, fun i => ?_, sl, fun i hi j hj => ⟨?_, fun ne => ?_⟩⟩
  · show x i 19 - y i 19 - _ = 0; rw [x0]; omega
  · have t := T' i hi j hj
    have e : x i j = p i j + (cut (fun _ => l.length * 67108864 + (9223372036854775808 + o')) j + a i j) := rfl
    have e' : y i j = 8192 * (q i * cut (fun _ => 1) j + cut q j) + b i j := rfl
    have g := gmF_eq l i j
    have ep : p i j = (l.map fun C => colE C i * colE C j).sum := by simp only [pd, cut_lt hj]
    rw [← ep] at g
    rw [cut_lt hj] at e
    rw [cut_lt hj, cut_lt hj] at e'
    have s : σ i j + y i j + 9223372036854775808 = x i j := by
      show x i j - y i j - cut (fun _ => 9223372036854775808) j + y i j + 9223372036854775808 = x i j
      rw [cut_lt hj]; omega
    rw [e, e'] at s
    have g : ((p i j + l.length * 67108864 : ℕ) : ℤ) - ((8192 * (q i + q j) : ℕ) : ℤ) = gmF l i j := g
    have s := congrArg (Nat.cast (R := ℤ)) s
    push_cast at s g ⊢
    linarith
  · have := M (20 * i + j) (by omega)
    simp only [show (20 * i + j) / 20 = i by omega, show (20 * i + j) % 20 = j by omega] at this
    rw [if_pos ⟨ne, hj⟩] at this
    exact lt_of_high (w := 64) (k := 28) (by norm_num) ((sl i j).trans (by norm_num)) this
/-! ### Balls -/
/-- the numbers of a ball: `D` (degree 1, up), `E` (degree 1, down), `F` (degree 2) -/
structure BqP (b : Bq) (D E F : ℕ → ℕ → ℕ) : Prop where
  d1 : b.d1 = mt D
  e1 : b.e1 = mt E
  d2 : b.d2 = mt F
  lD : ∀ i j, D i j < 1073741824
  lE : ∀ i j, E i j < 1073741824
  lF : ∀ i j, F i j < 1073741824
  zD : ∀ i, D i 19 = 0
  zE : ∀ i, E i 19 = 0
  zF : ∀ i, F i 19 = 0
omit P in
/-- the sums of a list of balls with their multipliers -/
theorem balS_sound {f : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ {l : List (ℕ × Bq)} {n a b c k : ℕ}, balS f l n a b c k = true →
    n + (l.map Prod.fst).sum ≤ 4096 ∧ f (a + (l.map fun p => p.1 * p.2.d1).sum) (b + (l.map fun p => p.1 * p.2.e1).sum) (c + (l.map fun p => p.1 * p.2.d2).sum)
      (k + (l.map fun p => p.1 * p.2.k).sum) = true := by
  intro l
  induction l with
  | nil =>
    intro n a b c k h
    have h : (Nat.ble n 4096 && f a b c k) = true := h
    rw [Bool.and_eq_true] at h
    exact ⟨by simpa using and_ble.mp h.1, by simpa using h.2⟩
  | cons p l ih =>
    intro n a b c k h
    have h : balS f l (n + p.1) (a + p.1 * p.2.d1) (b + p.1 * p.2.e1) (c + p.1 * p.2.d2) (k + p.1 * p.2.k) = true := h
    have := ih h
    simp only [List.map_cons, List.sum_cons, ← add_assoc]
    exact this
omit P in
theorem sum_mt {g : Bq → ℕ} {D : Bq → ℕ → ℕ → ℕ} : ∀ {l : List (ℕ × Bq)}, (∀ p ∈ l, g p.2 = mt (D p.2)) →
    (l.map fun p => p.1 * g p.2).sum = mt fun i j => (l.map fun p => p.1 * D p.2 i j).sum := by
  intro l
  induction l with
  | nil => intro _; simp only [List.map_nil, List.sum_nil]; exact mt_zero.symm
  | cons p l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun q hq => h q (by simp [hq]), h p (by simp), mt_mul, mt_add]
omit P in
theorem sum_lt4 {D : Bq → ℕ → ℕ → ℕ} {l : List (ℕ × Bq)} (h : ∀ p ∈ l, ∀ i j, D p.2 i j < 1073741824) (n : (l.map Prod.fst).sum ≤ 4096) (i j : ℕ) :
    (l.map fun p => p.1 * D p.2 i j).sum < 4398046511104 := by
  have : (l.map fun p => p.1 * D p.2 i j).sum ≤ (l.map Prod.fst).sum * 1073741823 := by
    clear n
    induction l with
    | nil => simp
    | cons p l ih =>
      have := ih fun q hq => h q (by simp [hq])
      have := Nat.mul_le_mul_left p.1 (Nat.le_of_lt_succ (h p (by simp) i j))
      simp only [List.map_cons, List.sum_cons]
      rw [add_mul]; omega
  omega

/-! ### The six matrices -/
/-- the six matrices with the entries `σ l i j` -/
structure S6P (S : S6) (σ : ℕ → ℕ → ℕ → ℕ) : Prop where
  s1 : S.s1 = mt (σ 0)
  s2 : S.s2 = mt (σ 1)
  s3 : S.s3 = mt (σ 2)
  s4 : S.s4 = mt (σ 3)
  s5 : S.s5 = mt (σ 4)
  s6 : S.s6 = mt (σ 5)
  h : S.h = mt fun i j => σ 0 i j + (σ 1 i j + (σ 2 i j + (σ 3 i j + (σ 4 i j + σ 5 i j))))
  lt : ∀ l i j, σ l i j < 1125899906842624
  off : ∀ l < 6, ∀ i < 19, ∀ j < 19, i ≠ j → σ l i j < 268435456

/-- the columns of the degree `l` -/
def colsF (l : Lq) (k : ℕ) : List ℕ := match k with
  | 0 => l.L1 | 1 => l.L2 | 2 => l.L3 | 3 => l.L4 | 4 => l.L5 | 5 => l.L6 | _ => []
/-- the offsets of the degrees -/
def offF (o1 o2 : ℕ) (k : ℕ) : ℕ := if k = 0 then o1 else o2

theorem matsF_sound {q : Cq} (hq : q.mc = c) {o1 o2 : ℕ} (e1 : q.o1 = 9223372036854775808 + o1) (e2 : q.o2 = 9223372036854775808 + o2) (h1 : o1 < 1073741824) (h2 : o2 < 1073741824)
    {a b d : ℕ → ℕ → ℕ} (ha : ∀ i j, a i j < 4398046511104) (hb : ∀ i j, b i j < 4398046511104) (hd : ∀ i j, d i j < 4398046511104)
    (a0 : ∀ i, a i 19 = 0) (b0 : ∀ i, b i 19 = 0) (d0 : ∀ i, d i 19 = 0) {l : Lq} {f : S6 → Bool} (h : matsF q l (mt a) (mt b) (mt d) f = true) :
    ∃ S σ, f S = true ∧ S6P S σ ∧ ∀ k < 6, ∀ i < 19, ∀ j < 19,
      (σ k i j : ℤ) = gmF (colsF l k) i j + offF o1 o2 k + (if k = 0 then (a i j : ℤ) - b i j else if k = 1 then (d i j : ℤ) else 0) := by
  subst hq
  unfold matsF at h
  rw [e1, e2] at h
  have z : (0 : ℕ) = mt fun _ _ => 0 := mt_zero.symm
  obtain ⟨σ1, h, z1, l1, g1⟩ := matS_sound P h1 ha hb a0 b0 h
  have step : ∀ {l : List ℕ} {f : ℕ → Bool}, matS q.mc (9223372036854775808 + o2) 0 0 l f = true → ∃ σ : ℕ → ℕ → ℕ, f (mt σ) = true ∧ (∀ i, σ i 19 = 0) ∧
      (∀ i j, σ i j < 1125899906842624) ∧ ∀ i < 19, ∀ j < 19, (σ i j : ℤ) = gmF l i j + o2 ∧ (i ≠ j → σ i j < 268435456) := fun {l f} h => by
    rw [z] at h
    obtain ⟨σ, h, z1, l1, g1⟩ := matS_sound P h2 (a := fun _ _ => 0) (b := fun _ _ => 0) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ => rfl) (fun _ => rfl) h
    exact ⟨σ, h, z1, l1, fun i hi j hj => ⟨by have := (g1 i hi j hj).1; simpa using this, (g1 i hi j hj).2⟩⟩
  have h' : ∀ F, matS q.mc (9223372036854775808 + o2) (mt d) 0 l.L2 F = true → matS q.mc (9223372036854775808 + o2) (mt d) (mt fun _ _ => 0) l.L2 F = true :=
    fun F h => by rw [mt_zero]; exact h
  obtain ⟨σ2, h, z2, l2, g2⟩ := matS_sound P h2 (b := fun _ _ => 0) hd (fun _ _ => by norm_num) d0 (fun _ => rfl) (h' _ h)
  obtain ⟨σ3, h, z3, l3, g3⟩ := step h
  obtain ⟨σ4, h, z4, l4, g4⟩ := step h
  obtain ⟨σ5, h, z5, l5, g5⟩ := step h
  obtain ⟨σ6, h, z6, l6, g6⟩ := step h
  rw [frc_eq] at h
  let σ : ℕ → ℕ → ℕ → ℕ := fun k => match k with
    | 0 => σ1 | 1 => σ2 | 2 => σ3 | 3 => σ4 | 4 => σ5 | 5 => σ6 | _ => fun _ _ => 0
  refine ⟨_, σ, h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun l i j => ?_, fun l hl i hi j hj ne => ?_⟩, fun k hk i hi j hj => ?_⟩
  · show mt σ1 + (mt σ2 + (mt σ3 + (mt σ4 + (mt σ5 + mt σ6)))) = _
    rw [mt_add, mt_add, mt_add, mt_add, mt_add]; rfl
  · match l with
    | 0 => exact l1 i j
    | 1 => exact l2 i j
    | 2 => exact l3 i j
    | 3 => exact l4 i j
    | 4 => exact l5 i j
    | 5 => exact l6 i j
    | _ + 6 => show (0 : ℕ) < _; norm_num
  · interval_cases l
    exacts [(g1 i hi j hj).2 ne, (g2 i hi j hj).2 ne, (g3 i hi j hj).2 ne, (g4 i hi j hj).2 ne, (g5 i hi j hj).2 ne, (g6 i hi j hj).2 ne]
  · interval_cases k
    · have := (g1 i hi j hj).1; show (σ1 i j : ℤ) = _; rw [this]; simp only [colsF, offF, if_true]; ring
    · have := (g2 i hi j hj).1; show (σ2 i j : ℤ) = _; rw [this]; simp [colsF, offF]
    · have := (g3 i hi j hj).1; show (σ3 i j : ℤ) = _; rw [this]; simp [colsF, offF]
    · have := (g4 i hi j hj).1; show (σ4 i j : ℤ) = _; rw [this]; simp [colsF, offF]
    · have := (g5 i hi j hj).1; show (σ5 i j : ℤ) = _; rw [this]; simp [colsF, offF]
    · have := (g6 i hi j hj).1; show (σ6 i j : ℤ) = _; rw [this]; simp [colsF, offF]
end
end CAP.Face
