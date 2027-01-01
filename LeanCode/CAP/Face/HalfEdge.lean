module

public import CAP.Face.HalfSlab
public import CAP.Face.Half

/-! # The losses and the sides of the test of the second order -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### Constants -/
structure HkP (k : Hk) : Prop where
  M29 : k.M29 = pk B 50 fun _ => 536870911
  M17 : k.M17 = pk B 50 fun _ => 131071
  O1 : k.O1 = pk B 49 fun _ => 1
  O5 : k.O5 = pk B 50 fun _ => 1
  H1 : k.H1 = pk B NL fun _ => 2147483648
  Mx : k.Mx = pk B NL fun _ => 2147483640

/-- a shift inside the lanes and a mask -/
theorem shr_low {n s k x : ℕ} (h : s + k ≤ 32) : (x >>> s) &&& pk B n (fun _ => 2 ^ k - 1) = pk B n fun i => dg B x i / 2 ^ s % 2 ^ k := by
  have w : (2 : ℕ) ^ 32 = B := by norm_num
  rw [← w, land_low (w := 32) (k := k) (by omega)]
  refine pk_congr fun i _ => ?_
  unfold dg
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, mul_comm (2 ^ s), ← Nat.div_div_eq_div_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  generalize x / (2 ^ 32) ^ i = y
  rw [show (2 : ℕ) ^ 32 = 2 ^ s * 2 ^ (32 - s) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
theorem dg_big {x a : ℕ} (h : x < B ^ 50) (ha : 50 ≤ a) : dg B x a = 0 := by
  unfold dg; rw [Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) ha))]
theorem shl_lane {f : ℕ → ℕ} (h : f 49 = 0) : pk B 50 f <<< 32 = pk B 50 fun i => if i = 0 then 0 else f (i - 1) := by
  have e : pk B 50 f = pk B 49 f := by
    rw [pk_congr (n := 50) (g := fun i => if i < 49 then f i else 0) fun i hi => by
      split_ifs with c
      · rfl
      · rw [show i = 49 by omega, h], pk_extend (n := 49) (m := 50) (fun i hi => if_neg (by omega)) (by norm_num)]
    exact pk_congr fun i hi => if_pos hi
  rw [Nat.shiftLeft_eq, show (2 : ℕ) ^ 32 = B by norm_num, mul_comm, e]
  show _ = pk B (49 + 1) _
  rw [pk_succ B 49, if_pos rfl, zero_add]
  congr 1
theorem ones49 : pk B 49 (fun _ => 1) = pk B 50 fun a => if a < 49 then 1 else 0 := by
  rw [pk_extend (n := 49) (m := 50) (fun i hi => if_neg (by omega)) (by norm_num)]
  exact pk_congr fun i hi => (if_pos hi).symm

/-- the losses: `l'` on the intervals, `l` at the nodes, unit `2^-40` -/
structure LosH (m : ℕ) (e : ℕ → ℕ) (l l' : ℕ) : Prop where
  a : ∀ a < 50, dg B l a < 2147483648
  b : ∀ a < 50, dg B l' a < 2147483648
  c : ∀ a < 49, dg B l' a + 3 * (m * e a) ≤ 4 * dg B l a
  d : ∀ a < 49, dg B l' a + 3 * (m * e a) ≤ 4 * dg B l (a + 1)
  e : ∀ a < 50, m * e a ≤ dg B l' a
  z : dg B l' 49 = 0

section
variable {n far o1 o2 oc : ℕ} {R : List Row} {hats : List ℕ} {c : Sc} {bb : ℕ → ℕ} {hk gk : ℕ → ℕ → ℕ} {e : ℕ → ℕ} (P : ScP n far o1 o2 oc R hats c bb hk gk e) {k : Hk} (Q : HkP k)
include P Q
theorem losH_sound {m l l' : ℕ} (hm : m ≤ 1024) (h : losH c k m l l' = true) : LosH m e l l' := by
  have h : ((noB l c.H && (noB l' c.H && (Nat.beq (l >>> 1600) 0 && Nat.beq (l' >>> 1568) 0))) && (allB (l' + c.H - m * c.E) c.H &&
    frc (m * c.E + ((((l' - m * c.E) >>> 2) &&& k.M29) + k.O1)) fun q => allB (l + c.H - q) c.H && allB (l + c.H - q <<< 32) c.H)) = true := h
  simp only [Bool.and_eq_true, noB_iff, allB_iff, frc_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have h3 : l >>> 1600 = 0 := Nat.eq_of_beq_eq_true h3
  have h4 : l' >>> 1568 = 0 := Nat.eq_of_beq_eq_true h4
  have l1 : l < B ^ 50 := by rw [← two1920']; exact lt_of_shift h3
  have l2' : l' < B ^ 49 := by have := lt_of_shift h4; rwa [show (2 : ℕ) ^ 1568 = B ^ 49 by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]] at this
  have l2 : l' < B ^ 50 := l2'.trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [P.H] at h1 h2 h5 h6 h7
  have a1 := low31 l1 h1
  have a2 := low31 l2 h2
  have e1 := pk_dg l1
  have e2 := pk_dg l2
  have lt : ∀ {f : ℕ → ℕ}, (∀ a < 50, f a < 2147483648) → ∀ a < 50, ∀ g, f a + 2147483648 - g < B := fun {f} h a ha g => by have := h a ha; omega
  have b : ∀ i < 50, m * e i ≤ 2147482624 := fun i hi => (Nat.mul_le_mul hm (P.e1 i hi)).trans (by norm_num)
  have z49 : dg B l' 49 = 0 := by unfold dg; rw [Nat.div_eq_of_lt l2']
  have cr : ∀ a < 50, m * e a ≤ dg B l' a := fun a ha => by
    rw [P.E, ← e2, pk_mul, pk_add, pk_sub fun i hi => by have := b i hi; omega] at h5
    have := top_lanes' (t := h5) (hf := fun i hi => lt a2 i hi _) a ha
    have := b a ha
    omega
  have eD : l' - m * c.E = pk B 50 fun a => dg B l' a - m * e a := by
    rw [P.E, pk_mul]; nth_rewrite 1 [← e2]; exact pk_sub cr
  have lD : ∀ a < 50, dg B l' a - m * e a < B := fun a ha => by have := a2 a ha; omega
  have eq : m * c.E + ((((l' - m * c.E) >>> 2) &&& k.M29) + k.O1) = pk B 50 fun a => m * e a + ((dg B l' a - m * e a) / 4 + if a < 49 then 1 else 0) := by
    have o : k.O1 = pk B 50 fun a => if a < 49 then 1 else 0 := by rw [Q.O1, ones49]
    rw [eD, Q.M29, show 536870911 = 2 ^ 29 - 1 by norm_num, shr_low (by norm_num), o, P.E, pk_mul, pk_add, pk_add]
    refine pk_congr fun i hi => ?_
    rw [dg_pk lD hi]
    have := a2 i hi
    rw [Nat.mod_eq_of_lt (show (dg B l' i - m * e i) / 2 ^ 2 < 2 ^ 29 by norm_num; omega)]
    norm_num
  rw [eq] at h6 h7
  have qb : ∀ i < 50, m * e i + ((dg B l' i - m * e i) / 4 + if i < 49 then 1 else 0) ≤ 2147483648 := fun i hi => by have := cr i hi; have := a2 i hi; split_ifs <;> omega
  have x1 : ∀ a < 50, m * e a + ((dg B l' a - m * e a) / 4 + if a < 49 then 1 else 0) ≤ dg B l a := fun a ha => by
    rw [← e1, pk_add, pk_sub fun i hi => by have := qb i hi; omega] at h6
    have := top_lanes' (t := h6) (hf := fun i hi => lt a1 i hi _) a ha
    have := qb a ha
    omega
  have x2 : ∀ a < 49, m * e a + ((dg B l' a - m * e a) / 4 + if a < 49 then 1 else 0) ≤ dg B l (a + 1) := fun a ha => by
    have c49 := cr 49 (by norm_num)
    have q49 : m * e 49 + ((dg B l' 49 - m * e 49) / 4 + if 49 < 49 then 1 else 0) = 0 := by rw [z49] at c49 ⊢; rw [if_neg (by norm_num)]; omega
    rw [shl_lane q49, ← e1, pk_add, pk_sub fun i hi => by
      split_ifs with c
      · omega
      · have := qb (i - 1) (by omega); split_ifs at this <;> omega
      · have := qb (i - 1) (by omega); split_ifs at this <;> omega] at h7
    have := top_lanes' (t := h7) (hf := fun i hi => lt a1 i hi _) (a + 1) (by omega)
    rw [if_neg (by omega), Nat.add_sub_cancel] at this
    have := qb a (by omega)
    omega
  refine ⟨a1, a2, fun a ha => ?_, fun a ha => ?_, cr, z49⟩
  · have := x1 a (by omega); have := cr a (by omega); rw [if_pos ha] at *; omega
  · have := x2 a ha; have := cr a (by omega); rw [if_pos ha] at *; omega

/-- the net losses of the intervals -/
theorem lamH_sound {m l l' : ℕ} (H : LosH m e l l') : lamH c k m l' < B ^ 50 ∧ (∀ a, dg B (lamH c k m l') a ≤ 131072) ∧ dg B (lamH c k m l') 49 = 0 ∧
    ∀ a < 49, dg B l' a - m * e a ≤ 16384 * dg B (lamH c k m l') a := by
  have o : k.O1 = pk B 50 fun a => if a < 49 then 1 else 0 := by rw [Q.O1, ones49]
  have e' : lamH c k m l' = pk B 50 fun a => dg B (l' - m * c.E) a / 2 ^ 14 % 2 ^ 17 + if a < 49 then 1 else 0 := by
    show (((l' - m * c.E) >>> 14) &&& k.M17) + k.O1 = _
    rw [Q.M17, show 131071 = 2 ^ 17 - 1 by norm_num, shr_low (by norm_num), o, pk_add]
  have lt : ∀ a < 50, dg B (l' - m * c.E) a / 2 ^ 14 % 2 ^ 17 + (if a < 49 then 1 else 0) ≤ 131072 := fun a _ => by
    have := Nat.mod_lt (dg B (l' - m * c.E) a / 2 ^ 14) (show 0 < 2 ^ 17 by norm_num)
    norm_num at this ⊢; split_ifs <;> omega
  have lt' : ∀ a < 50, dg B (l' - m * c.E) a / 2 ^ 14 % 2 ^ 17 + (if a < 49 then 1 else 0) < B := fun a ha => (lt a ha).trans_lt (by norm_num)
  have L : lamH c k m l' < B ^ 50 := by rw [e']; exact pk_lt lt'
  -- the lanes of the difference
  have D : ∀ a < 50, dg B (l' - m * c.E) a = dg B l' a - m * e a := fun a ha => by
    have hh : l' - m * c.E = pk B 50 (fun a => dg B l' a - m * e a) + B ^ 50 * (l' / B ^ 50) := by
      have s : pk B 50 (dg B l') = l' % B ^ 50 := by
        rw [← pk_dg (Nat.mod_lt l' (show 0 < B ^ 50 by positivity))]
        exact pk_congr fun i hi => by rw [dg_mod hi]
      have q : pk B 50 (dg B l') - pk B 50 (fun a => m * e a) = pk B 50 fun a => dg B l' a - m * e a := pk_sub H.e
      have q' : pk B 50 (fun a => m * e a) ≤ pk B 50 (dg B l') := by
        have : pk B 50 (fun a => m * e a) + pk B 50 (fun a => dg B l' a - m * e a) = pk B 50 (dg B l') := by
          rw [pk_add]; exact pk_congr fun i hi => by have := H.e i hi; omega
        omega
      rw [P.E, pk_mul, ← q, s]
      rw [s] at q'
      have := Nat.mod_add_div l' (B ^ 50)
      omega
    rw [hh, ← dg_mod ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt fun i hi => by have := H.b i hi; omega), dg_pk (fun i hi => by have := H.b i hi; omega) ha]
  refine ⟨L, fun a => ?_, ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 50 with h | h
    · rw [e', dg_pk lt' h]; exact lt a h
    · rw [dg_big L h]; norm_num
  · rw [e', dg_pk lt' (by norm_num), D 49 (by norm_num), H.z]; norm_num
  · have := H.b a (by omega)
    rw [e', dg_pk lt' (by omega), if_pos ha, D a (by omega), Nat.mod_eq_of_lt (by norm_num; omega)]
    norm_num; omega
end

/-- the matrices that the faces share -/
theorem hsOf_sound {L : Lay} {H4 : ℕ} (P : LayP L H4) {k : Hk} (Q : HkP k) {V : ℕ} (lt : V < B ^ 50) (le : ∀ a, dg B V a ≤ 131072) (z : dg B V 49 = 0) {f : Hs → Bool} (t : hsOf L k V f = true) :
    ∃ h, f h = true ∧ HsP h (dg B V) := by
  have t : frc (k.H1 - V * L.C1) (fun HC => frc (k.H1 - ((V * L.P63) &&& L.Md) * L.R1) fun HB => frc (k.H1 - matK L V V 0) fun HQ =>
    frc (V + V <<< 32) fun V' => frc (matK L V' V' 8) fun G => f ⟨L.O, k.Mx, k.H1, HC, HB, HQ, G, V, V'⟩) = true := t
  simp only [frc_eq] at t
  have z' : ∀ a, 49 ≤ a → dg B V a = 0 := fun a ha => by
    rcases ha.eq_or_lt with rfl | h
    · exact z
    · exact dg_big lt (by omega)
  have ok : vecOK H4 V = true := vecOK_of P lt fun i _ => (le i).trans_lt (by norm_num)
  have ok0 : vecOK H4 0 = true := vecOK_of P (by positivity) fun i _ => by unfold dg; simp
  have d0 : ∀ i, dg B 0 i = 0 := fun i => by unfold dg; simp
  have eC : V * L.C1 = pk B NL fun t => dg B V (t % 52) := by
    have := mat_eq P (K := 0) ok0 ok
    have e : matK L 0 V 0 = V * L.C1 := by
      show ((0 * L.P63) &&& L.Md) * L.R1 + (V * L.C1 + 0 * L.O) = _
      rw [zero_mul, Nat.zero_and, zero_mul, zero_mul, zero_add, add_zero]
    rw [e] at this
    rw [this]; exact pk_congr fun i _ => by rw [d0]; ring
  have eB : ((V * L.P63) &&& L.Md) * L.R1 = pk B NL fun t => dg B V (t / 52) := by
    have := mat_eq P (K := 0) ok ok0
    have e : matK L V 0 0 = ((V * L.P63) &&& L.Md) * L.R1 := by
      show ((V * L.P63) &&& L.Md) * L.R1 + (0 * L.C1 + 0 * L.O) = _
      rw [zero_mul, zero_mul, add_zero, add_zero]
    rw [e] at this
    rw [this]; exact pk_congr fun i _ => by rw [d0]; ring
  have tl := two_le le
  have eV : V + V <<< 32 = pk B 50 (two (dg B V)) := by
    nth_rewrite 1 2 [← pk_dg lt]
    rw [shl_lane z, pk_add]; rfl
  have lV : ∀ a < 50, two (dg B V) a < B := fun a _ => (tl a).trans_lt (by norm_num)
  have dV : ∀ a, dg B (V + V <<< 32) a = two (dg B V) a := fun a => by
    rcases lt_or_ge a 50 with h | h
    · rw [eV]; exact dg_pk lV h
    · unfold two
      rw [z' a (by omega), if_neg (by omega), z' (a - 1) (by omega), eV]
      exact dg_big (pk_lt lV) h
  have okV : vecOK H4 (V + V <<< 32) = true := vecOK_of P (by rw [eV]; exact pk_lt lV) fun i _ => by rw [dV]; exact (tl i).trans_lt (by norm_num)
  have ln : ∀ X a, b32 X (32 * a) = dg B X a := fun X a => by
    show (X >>> (32 * a)) % B = _
    unfold dg; rw [Nat.shiftRight_eq_div_pow, pow32]
  refine ⟨_, t, ⟨P.O, Q.Mx, Q.H1, ?_, ?_, ?_, ?_, eV, ln V, fun a => (ln _ a).trans (dV a), le⟩⟩
  · show k.H1 - V * L.C1 = _
    rw [Q.H1, eC, pk_sub fun i _ => by have := le (i % 52); omega]
  · show k.H1 - ((V * L.P63) &&& L.Md) * L.R1 = _
    rw [Q.H1, eB, pk_sub fun i _ => by have := le (i / 52); omega]
  · show k.H1 - matK L V V 0 = _
    rw [Q.H1, mat_eq P ok ok, pk_sub fun i _ => by have := le (i / 52); have := le (i % 52); omega]
    exact pk_congr fun i _ => by rw [add_zero]
  · show matK L (V + V <<< 32) (V + V <<< 32) 8 = _
    rw [mat_eq P okV okV]
    exact pk_congr fun i _ => by rw [dV, dV]

/-! ### Sides -/
/-- As `side_core`: the nodes pay the credit and a quarter of the net loss of the interval. -/
theorem side_coreQ {φ : ℕ → ℝ → ℝ} {N far : ℕ} {L : List Nd} {R : List Row} (T : TabR φ N far L R) {lam : ℕ} {H U : List ℕ} (hH : H.length ≤ N)
    {i : ℕ} (hi : i + 1 < L.length) {M' P0 P1 y0 y1 : ℕ}
    (l0 : corr lam far (K.sum H) H (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ M') (n0 : nod (K.sum H) H (R.getD i r0) (U.getD i 0) y0 P0 = true)
    (n1 : nod (K.sum H) H (R.getD (i+1) r0) (U.getD (i+1) 0) y1 P1 = true) (c0 : M' + 3 * (lam * (iv L i).e) ≤ 4 * P0) (c1' : M' + 3 * (lam * (iv L i).e) ≤ 4 * P1)
    {ℓ : ℝ} (hℓ : ((M' : ℝ) - lam * (iv L i).e) / 2 ^ 50 ≤ ℓ)
    {β : ℕ → ℝ} (hβ0 : β i = (y0 : ℝ) / 2 ^ 50 - 128) (hβ1 : β (i+1) = (y1 : ℝ) / 2 ^ 50 - 128) :
    SideQ L i (side φ L H U) β (lam / 2 ^ 20) (quoC L U far i) ℓ := by
  have hi' : i < L.length := by omega
  have ex := T.x i hi'
  have ex' := T.x (i+1) hi
  have he := T.e i hi
  have I0 := invOK_sound (by rw [ex]; exact (lt_of_le_of_lt (T.ax.nice i hi').2.1 (T.ax.nice i hi').2.2)) (T.I i hi')
  have I1 := invOK_sound (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.I (i+1) hi)
  obtain ⟨c1, C1, O1⟩ := invC_sound (by rw [ex, ex']; exact (T.ax.step i hi).2.2.1)
    (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.C i hi)
  obtain ⟨c2, O2, C2⟩ := T.B.series hH hi
  have V0 := T.B.value hH hi'
  have V1 := T.B.value hH hi
  have O7 := One.pl_mul T.ax (fun i => (U.getD i 0 : ℝ) / 2 ^ 30) (-4) 0 hi
  have lt : (nd L i).x < (nd L (i+1)).x := (T.ax.step i hi).2.2.1
  have p0 : pt L i = ((R.getD i r0).x : ℝ) / 16384 := by rw [ex]; rfl
  have p1 : pt L (i+1) = ((R.getD (i+1) r0).x : ℝ) / 16384 := by rw [ex']; rfl
  rw [← ex, ← ex'] at lt
  rw [← p0, ← p1] at O1 C1
  rw [← p0] at I0
  rw [← p1] at I1
  have F0 : (0 : ℝ) < far := by exact_mod_cast T.far0
  unfold quoC
  generalize hr : R.getD i r0 = r at *
  generalize hr' : R.getD (i+1) r0 = r' at *
  generalize hm : U.getD i 0 = m at *
  generalize hm' : U.getD (i+1) 0 = m' at *
  simp only [nod, Nat.mul_eq, Nat.add_eq] at n0 n1
  have h0 := Nat.le_of_ble_eq_true n0
  have h1 := Nat.le_of_ble_eq_true n1
  have wp : (0 : ℝ) < pt L (i+1) - pt L i := sub_pos.mpr (pt_lt T.ax hi)
  have wx : ((Nat.sub r'.x r.x : ℕ) : ℝ) = 16384 * (pt L (i+1) - pt L i) := by rw [sub_eq lt.le, p0, p1]; ring
  have Q := div_ge (Nat.sub m m' * Nat.sub r'.x r.x * 262144) far
  simp only [corr, Nat.mul_eq, Nat.add_eq] at l0
  generalize hdm : Nat.sub m m' = dm at *
  generalize Nat.div (dm * Nat.sub r'.x r.x * 262144) far = G2 at *
  have S := sub_ge (r.C + (dot H r.Q + (G2 + 1))) (K.sum H * 16777216)
  rw [mx_eq] at l0
  have m1 : ((lam * r.e : ℕ) : ℝ) ≤ M' := by exact_mod_cast (le_max_left _ _).trans l0
  have m2 : ((Nat.sub (r.C + (dot H r.Q + (G2 + 1))) (K.sum H * 16777216) : ℕ) : ℝ) ≤ M' := by exact_mod_cast (le_max_right _ _).trans l0
  have S' := S.trans m2
  clear S m2 l0
  generalize K.sum H = hs at *
  have h0' := (Nat.cast_le (α := ℝ)).mpr h0
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  have c0' := (Nat.cast_le (α := ℝ)).mpr c0
  have c1'' := (Nat.cast_le (α := ℝ)).mpr c1'
  push_cast at h0' h1' S' m1 Q V0 V1 C2 c0' c1''
  rw [wx] at Q
  have O := ((One.of_curved O1).add O2).add O7
  refine ⟨_, _, M' / 2 ^ 50, O.congr fun t _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold side mu; ring
  · rw [le_div_iff₀ (by positivity)]
    unfold sq8 at *
    generalize pt L (i+1) - pt L i = w at *
    have e5 : (4 * ((dm : ℝ) / 2 ^ 30) / (w * (far / 8192))) * (w ^ 2 / 8) * 2 ^ 50 = dm * (16384 * w) * 262144 / far := by
      field_simp; ring
    rw [le_div_iff₀ (by positivity)] at C1
    rw [← sub_div, le_div_iff₀ (by positivity)] at C2
    simp only [mul_zero, zero_mul, zero_div, add_zero]
    linarith
  · have : ((iv L i).e : ℝ) ≤ r.e := by exact_mod_cast he
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) lam)
    rw [le_div_iff₀ (by positivity)]
    calc (lam : ℝ) / 2 ^ 20 * ((iv L i).e / 2 ^ 30) * 2 ^ 50 = lam * (iv L i).e := by ring
      _ ≤ _ := this.trans m1
  · refine le_trans (le_of_eq ?_) hℓ; ring
  · simp only [hm, hβ0]
    have : (y0 : ℝ) / 2 ^ 50 - 128 + (M' / 2 ^ 50 + 3 * (lam / 2 ^ 20 * ((iv L i).e / 2 ^ 30))) / 4 = (y0 + (M' + 3 * (lam * (iv L i).e)) / 4 - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I0
    rw [← sub_div, div_le_iff₀ (by positivity)] at V0
    linarith
  · simp only [hm', hβ1]
    have : (y1 : ℝ) / 2 ^ 50 - 128 + (M' / 2 ^ 50 + 3 * (lam / 2 ^ 20 * ((iv L i).e / 2 ^ 30))) / 4 = (y1 + (M' + 3 * (lam * (iv L i).e)) / 4 - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I1
    rw [← sub_div, div_le_iff₀ (by positivity)] at V1
    linarith

section
variable {n far o1 o2 oc : ℕ} {R : List Row} {hats : List ℕ} {c : Sc} {bb : ℕ → ℕ} {hk gk : ℕ → ℕ → ℕ} {e : ℕ → ℕ} (P : ScP n far o1 o2 oc R hats c bb hk gk e)
include P
theorem shv_bdH {m l l' : ℕ} (hl : LosH m e l l') {nu : ℕ → ℕ} (hn : ht nu ≤ 1024) {j : ℕ} (hj : j < 100) :
    (if j < 50 then 1024 * dg B l (nn j) else 0) + (dt nu (fun k => hk k j) + gs nu fun k => gk k j) ≤ bb j + (if j < 50 then 0 else 1024 * dg B l' (nn (j - 50))) ∧
      4611686018427387904 ≤ shv bb hk gk nu l l' j ∧ shv bb hk gk nu l l' j ≤ 9230374236854775808 := by
  have a := dt_bd hn fun k hk' => P.hl k hk' j hj
  have b := gs_bd hn fun k hk' => P.gl k hk' j hj
  have c1 := P.lo j hj
  have c2 := P.hi j hj
  unfold shv
  by_cases h : j < 50
  · have := hl.a _ (nn_lt h)
    rw [if_pos h, if_pos h]; omega
  · have := hl.b _ (nn_lt (show j - 50 < 50 by omega))
    rw [if_neg h, if_neg h]; omega
theorem shF_eqH {m l l' : ℕ} (hl : LosH m e l l') {n0 n1 n2 n3 n4 n5 : ℕ} (hn : ht (six n0 n1 n2 n3 n4 n5) ≤ 1024) :
    shF c n0 n1 n2 n3 n4 n5 l l' = pk W 100 (shv bb hk gk (six n0 n1 n2 n3 n4 n5) l l') := by
  have e1 : (1024 * spd c l') <<< 3200 = pk W 100 fun j => if j < 50 then 0 else 1024 * dg B l' (nn (j - 50)) := by
    rw [spd_eq P.M, pk_mul, Nat.shiftLeft_eq, two3840, mul_comm, show 100 = 50 + 50 by norm_num, pk_append, pk_congr (n := 50) (g := fun _ => 0) (fun i hi => if_pos hi), pk_zero, zero_add]
    congr 1
    exact pk_congr fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have e2 : 1024 * spd c l = pk W 100 fun j => if j < 50 then 1024 * dg B l (nn j) else 0 := by
    rw [spd_eq P.M, pk_mul, pk_extend (n := 50) (m := 100) (fun i hi => if_neg (by omega)) (by norm_num)]
    exact pk_congr fun i hi => (if_pos hi).symm
  unfold shF
  show (c.BB + (1024 * spd c l') <<< 3200) - (1024 * spd c l + ((n0 * c.h0 + (n1 * c.h1 + (n2 * c.h2 + (n3 * c.h3 + (n4 * c.h4 + n5 * c.h5))))) +
    ((n0 - n1) * c.g0 + ((n1 - n2) * c.g1 + ((n2 - n3) * c.g2 + ((n3 - n4) * c.g3 + ((n4 - n5) * c.g4 + n5 * c.g5))))))) = _
  rw [e1, e2, P.BB, P.h0, P.h1, P.h2, P.h3, P.h4, P.h5, P.g0, P.g1, P.g2, P.g3, P.g4, P.g5]
  simp only [pk_mul, pk_add]
  rw [pk_sub]
  · rfl
  · intro j hj; exact (shv_bdH P hl hn hj).1

theorem outK_eq {O5 a b : ℕ} (h : O5 = pk B 50 fun _ => 1) :
    outK c O5 a b = pk W 100 fun j => if j < 50 then 0 else 4755801206503243776 * if a ≤ nn (j - 50) ∧ nn (j - 50) < b then 0 else 1 := by
  have m : ∀ c, O5 % 2 ^ (32 * c) = pk B 50 fun j => if j < c then 1 else 0 := fun c => by
    have w : (2 : ℕ) ^ (32 * c) = B ^ c := by rw [pow_mul]; norm_num
    rcases le_or_gt c 50 with hc | hc
    · have := win_lanes (n := 50) (s := 0) (m := c) (f := fun _ => 1) (fun _ _ => by norm_num) (by omega)
      rw [Nat.mul_zero, Nat.shiftRight_zero, ← h] at this
      rw [w, this, pk_extend (n := c) (m := 50) (fun i hi => if_neg (by omega)) hc]
      exact pk_congr fun i hi => (if_pos hi).symm
    · have l : O5 < B ^ 50 := by rw [h]; exact pk_lt fun _ _ => by norm_num
      rw [w, Nat.mod_eq_of_lt (l.trans_le (Nat.pow_le_pow_right (by norm_num) hc.le)), h]
      exact pk_congr fun i hi => (if_pos (by omega)).symm
  have z : O5 - (O5 % 2 ^ (32 * b) - O5 % 2 ^ (32 * a)) = pk B 50 fun j => if a ≤ j ∧ j < b then 0 else 1 := by
    rw [m b, m a]
    have d : (pk B 50 fun j => if j < b then 1 else 0) - (pk B 50 fun j => if j < a then 1 else 0) = pk B 50 fun j => if a ≤ j ∧ j < b then 1 else 0 := by
      rcases le_or_gt a b with ab | ab
      · rw [pk_sub fun i _ => by split_ifs <;> omega]
        exact pk_congr fun i _ => by split_ifs <;> omega
      · have e : (pk B 50 fun j => if j < a then 1 else 0) = (pk B 50 fun j => if j < b then 1 else 0) + pk B 50 fun j => if b ≤ j ∧ j < a then 1 else 0 := by
          rw [pk_add]; exact pk_congr fun i _ => by split_ifs <;> omega
        rw [e, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)]
        exact (pk_zero B 50).symm.trans (pk_congr fun i _ => (if_neg (by omega)).symm)
    rw [d, h, pk_sub fun i _ => by split_ifs <;> omega]
    exact pk_congr fun i _ => by split_ifs <;> omega
  show (4755801206503243776 * spd c (O5 - (O5 % 2 ^ (32 * b) - O5 % 2 ^ (32 * a)))) <<< 3200 = _
  rw [z, spd_eq P.M, pk_mul, Nat.shiftLeft_eq, two3840, mul_comm, show 100 = 50 + 50 by norm_num, pk_append, pk_congr (n := 50) (f := fun j => if j < 50 then 0 else _) (g := fun _ => 0) (fun i hi => if_pos hi), pk_zero,
    zero_add]
  congr 1
  exact pk_congr fun i hi => by rw [if_neg (by omega), Nat.add_sub_cancel_left, dg_pk (fun j _ => by split_ifs <;> norm_num) (nn_lt hi)]

/-- **The function of an edge in lanes.** `w`: numbers that are added at some of the intervals; the test says nothing about these. -/
theorem sideH_sound {φ : ℕ → ℝ → ℝ} {L : List Nd} (T : TabR φ 12 far L R) (hL : L.length = 50) (hn60 : n = 50) (ho : oc ≤ 144115188075855872) {s0 : ℕ} {g : Eg} (G : EgP s0 R g)
    {S : S6} {σ : ℕ → ℕ → ℕ → ℕ} (H : S6P S σ) {y z : ℕ} (hy : y < 19) (hz : z < 19) (ne : y ≠ z) {m l l' : ℕ} (hl : LosH m e l l') (ee : ∀ i, i + 1 < L.length → e i = (iv L i).e) {nu : ℕ → ℕ} (hn : ht nu ≤ 1024)
    {U : List ℕ} (hU : ∀ a < 50, U.getD a 0 = 1024 * dt nu fun k => ln (hats.getD k 0) a) {w : ℕ → ℕ} (w0 : ∀ j < 50, w j = 0) (wb : ∀ j < 100, w j ≤ 4755801206503243776)
    (h : allB (pairE S g.t (pk W 100 fun j => shv bb hk gk nu l l' j + w j) g.K (64 * (20 * y + z))) g.H = true) :
    ∃ x : ℕ → ℕ, mrF g.lo (pairE S g.t (pk W 100 fun j => shv bb hk gk nu l l' j + w j) g.K (64 * (20 * y + z)) % g.lo.P2) = pk B 50 x ∧ (∀ a < 50, x a ≤ 2100000000) ∧
      ∀ i, i + 1 < L.length → w (50 + nl i) = 0 → SideQ L i (side φ L (hh o1 o2 fun k => σ k y z) U) (fun a => (x a : ℝ) / 2 ^ 26 - oc / 2 ^ 50) (m / 2 ^ 10) (quoC L U far i) (((dg B l' i : ℝ) - m * e i) / 2 ^ 40) := by
  obtain ⟨X, TX, Xv, Xq⟩ := G.T
  subst hn60
  rw [pairE_eq H TX rfl (fun j hj => (shv_bdH P hl hn hj).2.1.trans (Nat.le_add_right _ _)) G.K hy hz ne] at h ⊢
  have s1 : ∀ k < 6, (fun k => σ k y z) k < 268435456 := fun k hk => H.off k hk y hy z hz ne
  generalize (fun k => σ k y z) = s at *
  have hts := ht_le s1
  have d1 : ∀ j < 100, dt s (fun k => X k j) ≤ 54043195528445952 := fun j hj => dt_le s1 fun k hk => TX.le k hk j hj
  rw [G.H, allB_iff] at h
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ, E = fun j => shv bb hk gk nu l l' j + w j + ht s * 16777216 - dt s fun k => X k j := ⟨_, rfl⟩
  rw [← hE] at h ⊢
  have El : ∀ j < 100, E j < 18446744073709551616 := fun j hj => by
    have := (shv_bdH P hl hn hj).2.2
    have := wb j hj
    rw [hE]; exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have Et := top_lanes (t := h) (hf := El)
  have Ev : ∀ j < 100, E j + dt s (fun k => X k j) = shv bb hk gk nu l l' j + w j + ht s * 16777216 := fun j hj => by
    have := Et j hj
    rw [hE] at this ⊢
    simp only at this ⊢; omega
  have M : pk W 100 E % g.lo.P2 = pk W 50 E := by
    rw [G.L.P2, show 100 = 50 + 50 by norm_num, pk_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt fun i hi => El i (by omega))]
  rw [M, mrF_eq G.L fun j hj => El j (by omega)]
  refine ⟨_, rfl, fun a ha => ?_, fun i hi hw => ?_⟩
  · have b := nl_lt ha
    have h1 := Et (nl a) (by omega)
    have h2 := Ev (nl a) (by omega)
    rw [w0 _ b, add_zero] at h2
    have h3 := (shv_bdH P hl hn (show nl a < 100 by omega)).2.2
    generalize E (nl a) = v at *
    omega
  have i60 : i < 49 := by omega
  -- the two ends
  have node : ∀ a < 50, nod (K.sum (hh o1 o2 s)) (hh o1 o2 s) (R.getD a r0) (U.getD a 0) (E (nl a) + 144115188075855872 - 9223372036854775808 - oc) (1024 * dg B l a) = true := fun a ha => by
    have b := nl_lt ha
    have h1 := Et (nl a) (by omega)
    have h2 := Ev (nl a) (by omega)
    rw [w0 _ b, add_zero] at h2
    have bd := (shv_bdH P hl hn (show nl a < 100 by omega)).1
    rw [dt_congr fun k hk => Xv a ha k hk] at h2
    have nd := P.nd a ha
    have e1 : dt nu (fun k => hk k (nl a)) = 4294967296 * dt nu fun k => ln (hats.getD k 0) a := by
      rw [dt_congr fun k hk' => P.hat k hk' a ha]; unfold dt; ring
    have e2 : gs nu (fun k => gk k (nl a)) = 0 := by
      have p : ∀ k < 6, (fun k => gk k (nl a)) k = 0 := fun k hk' => P.gz k hk' _ b
      unfold gs; rw [p 0 (by norm_num), p 1 (by norm_num), p 2 (by norm_num), p 3 (by norm_num), p 4 (by norm_num), p 5 (by norm_num)]; simp
    unfold shv at h2
    rw [if_pos b, if_pos b, nn_nl ha, e1, e2] at h2 bd
    rw [nod, sum_hh, dot_hh ((T.B.len a (by rw [hL]; exact ha)).1), hU a ha]
    refine Nat.ble_eq_true_of_le ?_
    simp only [Nat.add_eq, Nat.mul_eq]
    omega
  have ci : corr (1024 * m) far (K.sum (hh o1 o2 s)) (hh o1 o2 s) (R.getD i r0) (R.getD (i+1) r0) (U.getD i 0) (U.getD (i+1) 0) ≤ 1024 * dg B l' i := by
    have b := nl_lt (show i < 50 by omega)
    have h1 := Et (50 + nl i) (by omega)
    have h2 := Ev (50 + nl i) (by omega)
    rw [hw, add_zero] at h2
    have bd := (shv_bdH P hl hn (show 50 + nl i < 100 by omega)).1
    rw [dt_congr fun k hk => Xq i i60 k hk] at h2
    have iv := P.iv i (by omega)
    have sl := P.slope nu i (by omega)
    have e1 : dt nu (fun k => hk k (50 + nl i)) = 0 := by
      rw [dt_congr fun k hk' => P.hz k hk' _ b]; unfold dt; simp
    unfold shv at h2
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, nn_nl (by omega), e1] at h2 bd
    rw [corr, mx_eq, sum_hh, dot_hh ((T.B.len i (by omega)).2), hU i (by omega), hU (i+1) (by omega)]
    refine max_le ?_ ?_
    · show 1024 * m * _ ≤ _
      have a1 := hl.e i (by omega)
      have a2 := P.eR i (by omega)
      have := Nat.mul_le_mul_left m a2
      rw [mul_assoc]; omega
    · have sl : _ ≤ gs nu fun k => gk k (50 + nl i) := sl
      simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at sl ⊢
      omega
  have ei := ee i hi
  have side := side_coreQ (β := fun a => ((E (nl a) + 144115188075855872 - 9223372036854775808 - oc : ℕ) : ℝ) / 2 ^ 50 - 128)
    T (H := hh o1 o2 s) (by simp [hh]) hi ci (node i (by omega)) (node (i+1) (by omega)) (by rw [← ei]; have := hl.c i i60; calc
      1024 * dg B l' i + 3 * (1024 * m * e i) = 1024 * (dg B l' i + 3 * (m * e i)) := by ring
      _ ≤ 1024 * (4 * dg B l i) := Nat.mul_le_mul_left _ this
      _ = _ := by ring) (by rw [← ei]; have := hl.d i i60; calc
      1024 * dg B l' i + 3 * (1024 * m * e i) = 1024 * (dg B l' i + 3 * (m * e i)) := by ring
      _ ≤ 1024 * (4 * dg B l (i + 1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring) (ℓ := ((dg B l' i : ℝ) - m * e i) / 2 ^ 40) (by rw [← ei]; push_cast; exact le_of_eq (by ring)) rfl rfl
  have lam : ((1024 * m : ℕ) : ℝ) / 2 ^ 20 = m / 2 ^ 10 := by push_cast; ring
  rw [lam] at side
  have low : ∀ a < 50, ((E (nl a) / 16777216 % B : ℕ) : ℝ) / 2 ^ 26 - oc / 2 ^ 50 ≤ ((E (nl a) + 144115188075855872 - 9223372036854775808 - oc : ℕ) : ℝ) / 2 ^ 50 - 128 := fun a ha => by
    have h1 := Et (nl a) (by have := nl_lt ha; omega)
    generalize E (nl a) = v at *
    have q : (v / 16777216 % B) * 16777216 + 9223372036854775808 ≤ v := by omega
    have q' : ((v / 16777216 % B : ℕ) : ℝ) * 16777216 + 9223372036854775808 ≤ v := by exact_mod_cast q
    generalize v / 16777216 % B = w at *
    have r : ((v + 144115188075855872 - 9223372036854775808 - oc : ℕ) : ℝ) = v + 144115188075855872 - 9223372036854775808 - oc := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [r]
    linarith
  exact side.anti (low i (by omega)) (low (i+1) (by omega))
end

/-- What the test says about the edge `y z` with the transfer `t`: `a` holds its two vectors, which have the sum `2 x + 65535 s`; the first one is `x + t`. `C`: the intervals of its range. -/
def EdB (φ : ℕ → ℝ → ℝ) (L : List Nd) (U : List ℕ) (far m oc s0 o1 o2 : ℕ) (nl : ℕ → ℝ) (C : ℕ → Prop) (σ : ℕ → ℕ → ℕ → ℕ) (y z t a : ℕ) : Prop :=
  ∃ (a1 a2 : ℕ) (x : ℕ → ℕ), a = a1 + B ^ 50 * a2 ∧ a1 < B ^ 50 ∧ a2 < B ^ 50 ∧ a1 = pk B 50 x + t ∧ a1 + a2 = pk B 50 (fun i => 2 * x i + 65535 * s0) ∧ (∀ i < 50, x i ≤ 2100000000) ∧
    ∀ i, i + 1 < L.length → C i → SideQ L i (side φ L (hh o1 o2 fun k => σ k y z) U) (fun a => (x a : ℝ) / 2 ^ 26 - oc / 2 ^ 50) (m / 2 ^ 10) (quoC L U far i) (nl i)

section
variable {n far o1 o2 oc : ℕ} {R : List Row} {hats : List ℕ} {c : Sc} {bb : ℕ → ℕ} {hk gk : ℕ → ℕ → ℕ} {e : ℕ → ℕ} (P : ScP n far o1 o2 oc R hats c bb hk gk e)
include P
theorem edgH_sound {φ : ℕ → ℝ → ℝ} {L : List Nd} (T : TabR φ 12 far L R) (hL : L.length = 50) (hn60 : n = 50) (ho : oc ≤ 144115188075855872) {s0 : ℕ} {g : Eg} (G : EgP s0 R g)
    {S : S6} {σ : ℕ → ℕ → ℕ → ℕ} (H : S6P S σ) {m l l' : ℕ} (hl : LosH m e l l') (ee : ∀ i, i + 1 < L.length → e i = (iv L i).e) {nu : ℕ → ℕ} (hn : ht nu ≤ 1024)
    {U : List ℕ} (hU : ∀ a < 50, U.getD a 0 = 1024 * dt nu fun k => ln (hats.getD k 0) a) {Tr O5 : ℕ} (h5 : O5 = pk B 50 fun _ => 1) {f : ℕ → Bool} :
    ∀ {E : List (ℕ × ℕ)} {k X lo hi : ℕ} {kn : List Kn}, (∀ p ∈ E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) →
      edgH g c O5 (pk W 100 (shv bb hk gk nu l l')) S Tr f (qE E k) kn lo hi X = true →
      ∃ A : ℕ → ℕ, f (X + (B ^ 100) ^ k * pk (B ^ 100) E.length A) = true ∧
        ∀ i < E.length, EdB φ L U far m oc s0 o1 o2 (fun i => ((dg B l' i : ℝ) - m * e i) / 2 ^ 40) (fun j => l8 lo i ≤ j ∧ j + 1 < l8 hi i) σ (E.getD i (0, 0)).1 (E.getD i (0, 0)).2 (tv kn Tr k i) (A i) := by
  intro E
  induction E with
  | nil =>
    intro k X lo hi kn _ h
    have h : f X = true := h
    refine ⟨fun _ => 0, ?_, fun i hi => by simp at hi⟩
    rw [List.length_nil, pk_zero, mul_zero, add_zero]; exact h
  | cons p E ih =>
    intro k X lo up kn hE h
    cases kn with
    | nil => exact absurd h Bool.false_ne_true
    | cons K kn =>
      have h : frc (pairE S g.t (pk W 100 (shv bb hk gk nu l l') + outK c O5 (l8 lo 0) (l8 up 0 - 1)) g.K (64 * (20 * p.1 + p.2))) (fun Ev => allB Ev g.H && frc (mrF g.lo (Ev % g.lo.P2)) fun V =>
        frc ((Tr >>> (256 * k)) % 2 ^ 256) fun τ => frc (knV K τ) fun t => frc (lo >>> 8) fun lo' => frc (up >>> 8) fun up' => Nat.ble t (V + g.F) &&
          edgH g c O5 (pk W 100 (shv bb hk gk nu l l')) S Tr f (qE E (k + 1)) kn lo' up' (X + (twoV g V t) <<< (3200 * k))) = true := h
      rw [outK_eq P h5, pk_add] at h
      simp only [frc_eq, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨p1, p2, p3⟩ := hE p (by simp)
      obtain ⟨x, e1, x1, sp⟩ := sideH_sound P T hL hn60 ho G H p1 p2 p3 hl ee hn hU (fun j hj => if_pos hj) (fun j _ => by split_ifs <;> norm_num) h1
      rw [e1] at h2 h3
      have h2 := and_ble.mp h2
      have t0 : tv (K :: kn) Tr k 0 = knV K ((Tr >>> (256 * k)) % 2 ^ 256) := by unfold tv; rw [List.getD_cons_zero, add_zero]
      rw [← t0] at h2 h3
      generalize hT : tv (K :: kn) Tr k 0 = t at h2 h3
      have s2 := G.s1
      have F := G.F
      have sum : 2 * pk B 50 x + g.F = pk B 50 fun i => 2 * x i + 65535 * s0 := by rw [F, pk_mul, pk_add]
      have lt : pk B 50 (fun i => 2 * x i + 65535 * s0) < B ^ 50 := pk_lt fun i hi => by have := x1 i hi; omega
      obtain ⟨A, i1, i2⟩ := ih (fun q hq => hE q (by simp [hq])) h3
      refine ⟨fun i => if i = 0 then twoV g (pk B 50 x) t else A (i - 1), ?_, fun i hi => ?_⟩
      · rw [Nat.shiftLeft_eq, two3840'] at i1
        rw [List.length_cons, pk_succ, if_pos rfl]
        have : (fun i => (fun i => if i = 0 then twoV g (pk B 50 x) t else A (i - 1)) (i + 1)) = A := funext fun i => by simp
        rw [show pk (B ^ 100) E.length (fun i => if i + 1 = 0 then twoV g (pk B 50 x) t else A (i + 1 - 1)) = pk (B ^ 100) E.length A from congrArg _ this]
        refine Eq.trans (congrArg f ?_) i1
        rw [pow_succ]; ring
      · cases i with
        | succ i =>
          have := i2 i (by simpa using hi)
          have sh : ∀ x : ℕ, l8 (x >>> 8) i = l8 x (i + 1) := fun x => by
            show (x >>> 8 >>> (8 * i)) % 256 = (x >>> (8 * (i + 1))) % 256
            rw [← Nat.shiftRight_add, show 8 + 8 * i = 8 * (i + 1) by ring]
          rw [sh, sh] at this
          rw [show tv (K :: kn) Tr k (i + 1) = tv kn Tr (k + 1) i from tv_succ ..]
          simpa only [List.getD_cons_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using this
        | zero =>
          rw [hT]
          show EdB φ L U far m oc s0 o1 o2 (fun i => ((dg B l' i : ℝ) - m * e i) / 2 ^ 40) (fun j => l8 lo 0 ≤ j ∧ j + 1 < l8 up 0) σ p.1 p.2 t (twoV g (pk B 50 x) t)
          refine ⟨pk B 50 x + t, pk B 50 x + g.F - t, x, ?_, ?_, ?_, rfl, ?_, x1, fun i hi cv => sp i hi ?_⟩
          · unfold twoV
            show pk B 50 x + t + (pk B 50 x + g.F - t) <<< 1600 = _
            rw [Nat.shiftLeft_eq, two1920', mul_comm]
          · omega
          · omega
          · omega
          · rw [if_neg (by omega), Nat.add_sub_cancel_left, nn_nl (by omega), if_pos (by omega), mul_zero]
end

/-- the two vectors of the edges after the test of their bits -/
theorem edB_digits {φ : ℕ → ℝ → ℝ} {L : List Nd} {U : List ℕ} {far m oc s0 o1 o2 : ℕ} (ax : Axis L) (hL : L.length = 50) (s1 : s0 ≤ 256) {nl : ℕ → ℝ} {C : ℕ → Prop} {σ : ℕ → ℕ → ℕ → ℕ} {y z t a : ℕ}
    (h : EdB φ L U far m oc s0 o1 o2 nl C σ y z t a) (d : ∀ j < 100, dg B a j < 268435456) :
    ∃ a1 a2 : ℕ, a = a1 + B ^ 50 * a2 ∧ a1 < B ^ 50 ∧ a2 < B ^ 50 ∧ (∀ j < 50, dg B a1 j < 268435456) ∧ (∀ j < 50, dg B a2 j < 268435456) ∧
      ∃ tr : ℕ → ℝ, (∀ i, i + 1 < L.length → C i →
        SideQ L i (fun u => side φ L (hh o1 o2 fun k => σ k y z) U u + plf L tr u) (fun a => (dg B a1 a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (m / 2 ^ 10) (quoC L U far i) (nl i) ∧
        SideQ L i (fun u => side φ L (hh o1 o2 fun k => σ k y z) U u + plf L (fun a => -tr a) u) (fun a => (dg B a2 a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (m / 2 ^ 10)
          (quoC L U far i) (nl i)) ∧
        ∀ g : ℕ → ℕ, t = pk B 50 g → (∀ j < 50, g j < 268435456) → ∀ j < 50, tr j = (2 * g j - 65535 * s0) / 2 ^ 27 := by
  obtain ⟨a1, a2, x, e, l1, l2, xt, sm, x1, sp⟩ := h
  have d1 : ∀ j < 50, dg B a1 j < 268435456 := fun j hj => by
    have := d j (by omega)
    rwa [e, ← dg_mod hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l1] at this
  have d2 : ∀ j < 50, dg B a2 j < 268435456 := fun j hj => by
    have := d (50 + j) (by omega)
    rwa [e, ← dg_div, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l1, zero_add] at this
  have key : ∀ j < 50, dg B a1 j + dg B a2 j = 2 * x j + 65535 * s0 := fun j hj => by
    have h1 : a1 + a2 = pk B 50 fun j => dg B a1 j + dg B a2 j := by rw [← pk_add, pk_dg l1, pk_dg l2]
    rw [h1] at sm
    have := congrArg (fun T => dg B T j) sm
    have : dg B _ j = dg B _ j := this
    rwa [dg_pk (fun i hi => by have := d1 i hi; have := d2 i hi; omega) hj, dg_pk (fun i hi => by have := x1 i hi; omega) hj] at this
  refine ⟨a1, a2, e, l1, l2, d1, d2, fun j => ((dg B a1 j : ℝ) - x j) / 2 ^ 26 - 65535 * s0 / 2 ^ 27, fun i hi cv => ?_, fun g ct c2 j hj => ?_⟩
  rotate_left
  · -- the transfer from its lanes
    rw [ct, pk_add] at xt
    have := key j hj
    have e1 : dg B a1 j = x j + g j := by rw [xt]; exact dg_pk (fun i hi => by have := x1 i hi; have := c2 i hi; omega) hj
    show ((dg B a1 j : ℝ) - x j) / 2 ^ 26 - 65535 * s0 / 2 ^ 27 = _
    rw [e1]
    push_cast
    ring
  have k : ∀ j < 50, (dg B a1 j : ℝ) + dg B a2 j = 2 * x j + 65535 * s0 := fun j hj => by exact_mod_cast key j hj
  constructor
  · refine ((sp i hi cv).add_pl ax hi _).anti ?_ ?_
    · try simp only
      linarith
    · try simp only
      linarith
  · refine ((sp i hi cv).add_pl ax hi _).anti ?_ ?_
    · have := k i (by omega); try simp only
      linarith
    · have := k (i+1) (by omega); try simp only
      linarith
end CAP.Face
