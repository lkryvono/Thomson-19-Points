module

public import CAP.Face.FastSide
public import CAP.Face.EdgeSound

/-! # The edges in the fast test -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-- six numbers as a function -/
def six (n0 n1 n2 n3 n4 n5 : ℕ) (k : ℕ) : ℕ := [n0, n1, n2, n3, n4, n5].getD k 0
/-- losses of the slopes in the lane `j` -/
def gs (nu : ℕ → ℕ) (g : ℕ → ℕ) : ℕ := (nu 0 - nu 1) * g 0 + ((nu 1 - nu 2) * g 1 + ((nu 2 - nu 3) * g 2 + ((nu 3 - nu 4) * g 3 + ((nu 4 - nu 5) * g 4 + nu 5 * g 5))))
/-- the shared vector -/
def shv (bb : ℕ → ℕ) (hk gk : ℕ → ℕ → ℕ) (nu : ℕ → ℕ) (l l' j : ℕ) : ℕ :=
  bb j + (if j < 50 then 0 else 1024 * dg B l' (nn (j - 50))) - ((if j < 50 then 1024 * dg B l (nn j) else 0) + (dt nu (fun k => hk k j) + gs nu fun k => gk k j))

theorem dt_bd {nu V : ℕ → ℕ} (hn : ht nu ≤ 1024) (hV : ∀ k < 6, V k ≤ 4398046511104) : dt nu V ≤ 4503599627370496 := by
  have m : ∀ k < 6, nu k * V k ≤ nu k * 4398046511104 := fun k hk => Nat.mul_le_mul_left _ (hV k hk)
  have := m 0 (by norm_num); have := m 1 (by norm_num); have := m 2 (by norm_num); have := m 3 (by norm_num); have := m 4 (by norm_num); have := m 5 (by norm_num)
  unfold dt; unfold ht at hn; omega
theorem gs_bd {nu V : ℕ → ℕ} (hn : ht nu ≤ 1024) (hV : ∀ k < 6, V k ≤ 4398046511104) : gs nu V ≤ 4503599627370496 := by
  refine le_trans ?_ (dt_bd hn hV)
  unfold gs dt
  have m : ∀ a b c : ℕ, (a - b) * c ≤ a * c := fun a b c => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact Nat.add_le_add (m _ _ _) (Nat.add_le_add (m _ _ _) (Nat.add_le_add (m _ _ _) (Nat.add_le_add (m _ _ _) (Nat.add_le_add (m _ _ _) le_rfl))))

section
variable {n far o1 o2 oc : ℕ} {R : List Row} {hats : List ℕ} {c : Sc} {bb : ℕ → ℕ} {hk gk : ℕ → ℕ → ℕ} {e : ℕ → ℕ} (P : ScP n far o1 o2 oc R hats c bb hk gk e)
include P
theorem shv_bd {m l l' : ℕ} (hl : LosP m e l l') {nu : ℕ → ℕ} (hn : ht nu ≤ 1024) {j : ℕ} (hj : j < 100) :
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
theorem shF_eq {m l l' : ℕ} (hl : LosP m e l l') {n0 n1 n2 n3 n4 n5 : ℕ} (hn : ht (six n0 n1 n2 n3 n4 n5) ≤ 1024) :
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
  · intro j hj; exact (shv_bd P hl hn hj).1

/-- the tables of the degrees on the axis -/
structure EgP (s : ℕ) (R : List Row) (g : Eg) : Prop where
  T : ∃ X : ℕ → ℕ → ℕ, T6P 100 g.t X ∧ (∀ a < 50, ∀ k < 6, X k (nl a) = (R.getD a r0).P.getD (2 * k) 0) ∧ ∀ i < 49, ∀ k < 6, X k (50 + nl i) = (R.getD i r0).Q.getD (2 * k) 0
  K : g.K = pk W 100 fun _ => 16777216
  H : g.H = pk W 100 fun _ => 9223372036854775808
  F : g.F = pk B 50 fun _ => 65535 * s
  L : LoP g.lo
  s1 : s ≤ 256

/-- **The function of an edge in lanes.** -/
theorem sideF_sound {φ : ℕ → ℝ → ℝ} {L : List Nd} (T : TabR φ 12 far L R) (hL : L.length = 50) (hn60 : n = 50) (ho : oc ≤ 144115188075855872) {s0 : ℕ} {g : Eg} (G : EgP s0 R g)
    {S : S6} {σ : ℕ → ℕ → ℕ → ℕ} (H : S6P S σ) {y z : ℕ} (hy : y < 19) (hz : z < 19) (ne : y ≠ z) {m l l' : ℕ} (hl : LosP m e l l') {nu : ℕ → ℕ} (hn : ht nu ≤ 1024)
    {U : List ℕ} (hU : ∀ a < 50, U.getD a 0 = 1024 * dt nu fun k => ln (hats.getD k 0) a)
    (h : allB (pairE S g.t (pk W 100 (shv bb hk gk nu l l')) g.K (64 * (20 * y + z))) g.H = true) :
    ∃ x : ℕ → ℕ, mrF g.lo (pairE S g.t (pk W 100 (shv bb hk gk nu l l')) g.K (64 * (20 * y + z)) % g.lo.P2) = pk B 50 x ∧ (∀ a < 50, x a ≤ 2100000000) ∧
      ∀ i, i + 1 < L.length → SideP L i (side φ L (hh o1 o2 fun k => σ k y z) U) (fun a => (x a : ℝ) / 2 ^ 26 - oc / 2 ^ 50) (m / 2 ^ 10) (quoC L U far i) := by
  obtain ⟨X, TX, Xv, Xq⟩ := G.T
  subst hn60
  rw [pairE_eq H TX rfl (fun j hj => (shv_bd P hl hn hj).2.1) G.K hy hz ne] at h ⊢
  have s1 : ∀ k < 6, (fun k => σ k y z) k < 268435456 := fun k hk => H.off k hk y hy z hz ne
  generalize (fun k => σ k y z) = s at *
  have hts := ht_le s1
  have d1 : ∀ j < 100, dt s (fun k => X k j) ≤ 54043195528445952 := fun j hj => dt_le s1 fun k hk => TX.le k hk j hj
  rw [G.H, allB_iff] at h
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ, E = fun j => shv bb hk gk nu l l' j + ht s * 16777216 - dt s fun k => X k j := ⟨_, rfl⟩
  rw [← hE] at h ⊢
  have El : ∀ j < 100, E j < 18446744073709551616 := fun j hj => by
    have := (shv_bd P hl hn hj).2.2
    rw [hE]; exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have Et := top_lanes (t := h) (hf := El)
  have Ev : ∀ j < 100, E j + dt s (fun k => X k j) = shv bb hk gk nu l l' j + ht s * 16777216 := fun j hj => by
    have := Et j hj
    rw [hE] at this ⊢
    simp only at this ⊢; omega
  have M : pk W 100 E % g.lo.P2 = pk W 50 E := by
    rw [G.L.P2, show 100 = 50 + 50 by norm_num, pk_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt fun i hi => El i (by omega))]
  rw [M, mrF_eq G.L fun j hj => El j (by omega)]
  refine ⟨_, rfl, fun a ha => ?_, fun i hi => ?_⟩
  · have b := nl_lt ha
    have h1 := Et (nl a) (by omega)
    have h2 := Ev (nl a) (by omega)
    have h3 := (shv_bd P hl hn (show nl a < 100 by omega)).2.2
    generalize E (nl a) = v at *
    omega
  have i60 : i < 49 := by omega
  -- the two ends
  have node : ∀ a < 50, nod (K.sum (hh o1 o2 s)) (hh o1 o2 s) (R.getD a r0) (U.getD a 0) (E (nl a) + 144115188075855872 - 9223372036854775808 - oc) (1024 * dg B l a) = true := fun a ha => by
    have b := nl_lt ha
    have h1 := Et (nl a) (by omega)
    have h2 := Ev (nl a) (by omega)
    have bd := (shv_bd P hl hn (show nl a < 100 by omega)).1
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
    have bd := (shv_bd P hl hn (show 50 + nl i < 100 by omega)).1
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
  have side := side_core (β := fun a => ((E (nl a) + 144115188075855872 - 9223372036854775808 - oc : ℕ) : ℝ) / 2 ^ 50 - 128)
    T (H := hh o1 o2 s) (by simp [hh]) hi (ci.trans (Nat.mul_le_mul_left _ (hl.c i (by omega)))) (node i (by omega)) (ci.trans (Nat.mul_le_mul_left _ (hl.d i i60))) (node (i+1) (by omega)) rfl rfl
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

/-! ### All edges -/
theorem B120 : (B ^ 100 : ℕ) = B ^ 50 * B ^ 50 := by rw [← pow_add]
theorem two3840' (e : ℕ) : (2 : ℕ) ^ (3200 * e) = (B ^ 100) ^ e := by rw [pow_mul, show (2 : ℕ) ^ 3200 = B ^ 100 by rw [show B = 2 ^ 32 by norm_num, ← pow_mul]]

def kn0 : Kn := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- the transfer of the edge `i` of a list that starts with the number `k`, as lanes -/
def tv (kn : List Kn) (Tr k i : ℕ) : ℕ := knV (kn.getD i kn0) ((Tr >>> (256 * (k + i))) % 2 ^ 256)
theorem tv_succ (K : Kn) (kn : List Kn) (Tr k i : ℕ) : tv (K :: kn) Tr k (i + 1) = tv kn Tr (k + 1) i := by
  unfold tv; rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by ring]
/-- What the test says about the edge `y z` with the transfer `t`: `a` holds its two vectors, which have the sum `2 x + 65535 s`; the first one is `x + t`. -/
def EdA (φ : ℕ → ℝ → ℝ) (L : List Nd) (U : List ℕ) (far m oc s0 o1 o2 : ℕ) (σ : ℕ → ℕ → ℕ → ℕ) (y z t a : ℕ) : Prop :=
  ∃ (a1 a2 : ℕ) (x : ℕ → ℕ), a = a1 + B ^ 50 * a2 ∧ a1 < B ^ 50 ∧ a2 < B ^ 50 ∧ a1 = pk B 50 x + t ∧ a1 + a2 = pk B 50 (fun i => 2 * x i + 65535 * s0) ∧ (∀ i < 50, x i ≤ 2100000000) ∧
    ∀ i, i + 1 < L.length → SideP L i (side φ L (hh o1 o2 fun k => σ k y z) U) (fun a => (x a : ℝ) / 2 ^ 26 - oc / 2 ^ 50) (m / 2 ^ 10) (quoC L U far i)

section
variable {n far o1 o2 oc : ℕ} {R : List Row} {hats : List ℕ} {c : Sc} {bb : ℕ → ℕ} {hk gk : ℕ → ℕ → ℕ} {e : ℕ → ℕ} (P : ScP n far o1 o2 oc R hats c bb hk gk e)
include P
theorem edgF_sound {φ : ℕ → ℝ → ℝ} {L : List Nd} (T : TabR φ 12 far L R) (hL : L.length = 50) (hn60 : n = 50) (ho : oc ≤ 144115188075855872) {s0 : ℕ} {g : Eg} (G : EgP s0 R g)
    {S : S6} {σ : ℕ → ℕ → ℕ → ℕ} (H : S6P S σ) {m l l' : ℕ} (hl : LosP m e l l') {nu : ℕ → ℕ} (hn : ht nu ≤ 1024)
    {U : List ℕ} (hU : ∀ a < 50, U.getD a 0 = 1024 * dt nu fun k => ln (hats.getD k 0) a) {Tr : ℕ} {f : ℕ → Bool} :
    ∀ {E : List (ℕ × ℕ)} {k X : ℕ} {kn : List Kn}, (∀ p ∈ E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) →
      edgF g (pk W 100 (shv bb hk gk nu l l')) S Tr f (qE E k) kn X = true →
      ∃ A : ℕ → ℕ, f (X + (B ^ 100) ^ k * pk (B ^ 100) E.length A) = true ∧
        ∀ i < E.length, EdA φ L U far m oc s0 o1 o2 σ (E.getD i (0, 0)).1 (E.getD i (0, 0)).2 (tv kn Tr k i) (A i) := by
  intro E
  induction E with
  | nil =>
    intro k X kn _ h
    have h : f X = true := h
    refine ⟨fun _ => 0, ?_, fun i hi => by simp at hi⟩
    rw [List.length_nil, pk_zero, mul_zero, add_zero]; exact h
  | cons p E ih =>
    intro k X kn hE h
    cases kn with
    | nil => exact absurd h Bool.false_ne_true
    | cons K kn =>
      have h : frc (pairE S g.t (pk W 100 (shv bb hk gk nu l l')) g.K (64 * (20 * p.1 + p.2))) (fun Ev => allB Ev g.H && frc (mrF g.lo (Ev % g.lo.P2)) fun V =>
        frc ((Tr >>> (256 * k)) % 2 ^ 256) fun τ => frc (knV K τ) fun t => Nat.ble t (V + g.F) &&
          edgF g (pk W 100 (shv bb hk gk nu l l')) S Tr f (qE E (k + 1)) kn (X + (twoV g V t) <<< (3200 * k))) = true := h
      simp only [frc_eq, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨p1, p2, p3⟩ := hE p (by simp)
      obtain ⟨x, e1, x1, sp⟩ := sideF_sound P T hL hn60 ho G H p1 p2 p3 hl hn hU h1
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
          rw [show tv (K :: kn) Tr k (i + 1) = tv kn Tr (k + 1) i from tv_succ ..]
          simpa only [List.getD_cons_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using this
        | zero =>
          rw [hT]
          show EdA φ L U far m oc s0 o1 o2 σ p.1 p.2 t (twoV g (pk B 50 x) t)
          refine ⟨pk B 50 x + t, pk B 50 x + g.F - t, x, ?_, ?_, ?_, rfl, ?_, x1, by simpa using sp⟩
          · unfold twoV
            show pk B 50 x + t + (pk B 50 x + g.F - t) <<< 1600 = _
            rw [Nat.shiftLeft_eq, two1920', mul_comm]
          · omega
          · omega
          · omega
end

/-- the two vectors of the edges after the test of their bits -/
theorem edA_digits {φ : ℕ → ℝ → ℝ} {L : List Nd} {U : List ℕ} {far m oc s0 o1 o2 : ℕ} (ax : Axis L) (hL : L.length = 50) (s1 : s0 ≤ 256) {σ : ℕ → ℕ → ℕ → ℕ} {y z t a : ℕ}
    (h : EdA φ L U far m oc s0 o1 o2 σ y z t a) (d : ∀ j < 100, dg B a j < 268435456) :
    ∃ a1 a2 : ℕ, a = a1 + B ^ 50 * a2 ∧ a1 < B ^ 50 ∧ a2 < B ^ 50 ∧ (∀ j < 50, dg B a1 j < 268435456) ∧ (∀ j < 50, dg B a2 j < 268435456) ∧
      ∃ tr : ℕ → ℝ, (∀ i, i + 1 < L.length →
        SideP L i (fun u => side φ L (hh o1 o2 fun k => σ k y z) U u + plf L tr u) (fun a => (dg B a1 a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (m / 2 ^ 10) (quoC L U far i) ∧
        SideP L i (fun u => side φ L (hh o1 o2 fun k => σ k y z) U u + plf L (fun a => -tr a) u) (fun a => (dg B a2 a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (m / 2 ^ 10)
          (quoC L U far i)) ∧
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
  refine ⟨a1, a2, e, l1, l2, d1, d2, fun j => ((dg B a1 j : ℝ) - x j) / 2 ^ 26 - 65535 * s0 / 2 ^ 27, fun i hi => ?_, fun g ct c2 j hj => ?_⟩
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
  · refine ((sp i hi).add_pl ax hi _).anti ?_ ?_
    · try simp only
      linarith
    · try simp only
      linarith
  · refine ((sp i hi).add_pl ax hi _).anti ?_ ?_
    · have := k i (by omega); try simp only
      linarith
    · have := k (i+1) (by omega); try simp only
      linarith
theorem digits_all {n X : ℕ} {A : ℕ → ℕ} (hA : ∀ i < n, A i < B ^ 100) (hX : X = pk (B ^ 100) n A) {H : ℕ} (hH : H = pk B (100 * n) fun _ => 4026531840) (h : noB X H = true) :
    ∀ i < n, ∀ j < 100, dg B (A i) j < 268435456 := by
  have e : X = pk B (100 * n) fun t => dg B (A (t / 100)) (t % 100) := by
    rw [hX, ← pk_rows B 100 n (by norm_num) fun i j => dg B (A i) j]
    exact pk_congr fun i hi => (pk_dg (hA i hi)).symm
  rw [noB_iff, e, hH] at h
  have w : (2 : ℕ) ^ 32 = B := by norm_num
  intro i hi j hj
  have := zero_lanes (w := 32) (n := 100 * n) (f := fun t => dg B (A (t / 100)) (t % 100)) (h := fun _ => 4026531840) (fun t _ => by rw [w]; exact dg_lt (by norm_num) _ _)
    (fun _ _ => by norm_num) (by rw [w]; exact h) (100 * i + j) (by nlinarith)
  simp only [show (100 * i + j) / 100 = i by omega, show (100 * i + j) % 100 = j by omega] at this
  exact lt_of_high (w := 32) (k := 28) (by norm_num) (by rw [w]; exact dg_lt (by norm_num) _ _) this
/-- the vector of a side -/
theorem v32_eq {n e a1 a2 : ℕ} {A : ℕ → ℕ} (hA : ∀ i < n, A i < B ^ 100) (he : e < n) (h : A e = a1 + B ^ 50 * a2) (l1 : a1 < B ^ 50) (l2 : a2 < B ^ 50) (s : Bool) :
    v32 (pk (B ^ 100) n A) (xb e s) = cond s a1 a2 := by
  have p0 : 0 < B ^ 100 := by positivity
  have p1 : 0 < B ^ 50 := by positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt he
  have d : pk (B ^ 100) (e + k + 1) A / (B ^ 100) ^ e = A e + B ^ 100 * pk (B ^ 100) k fun i => A (e + (i + 1)) := by
    rw [show e + k + 1 = e + (k + 1) by ring, pk_append, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pk_lt fun i hi => hA i (by omega)), zero_add, pk_succ]; rfl
  unfold v32 xb
  cases s
  · show (_ >>> (3200 * e + 1600)) % 2 ^ 1600 = a2
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, two3840', d, two1920', h, B120, mul_assoc, add_assoc, ← mul_add,
      Nat.add_mul_div_left _ _ p1, Nat.div_eq_of_lt l1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l2]
  · show (_ >>> (3200 * e + 0)) % 2 ^ 1600 = a1
    rw [add_zero, Nat.shiftRight_eq_div_pow, two3840', d, two1920', h, B120, mul_assoc, add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l1]
end CAP.Face
