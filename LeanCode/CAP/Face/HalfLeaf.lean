module

public import CAP.Face.HalfEdge
public import CAP.Face.FastLeaf

/-! # What a leaf with the test of the second order proves

The final statement is `Cert`, as for the plain test (`FastLeaf.lean`). -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "W" => (18446744073709551616 : ℕ)
local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-! ### One face -/
section
variable {Kc n X E S T far : ℕ} {L : List Nd} {tb : List Tb} {D V A Q R hats : List ℕ} (C : CubeP Kc n X E S T far L tb D V A Q R hats)
include C
/-- `cube_face2` from the conditions of the second order; `r a t`: excess of the node `(a, t / 52, t % 52)`, unit `2^-23` -/
theorem cube_faceH {m : ℕ} {nu : List ℕ} (hnu : nu.length = hats.length)
    {d1 d2 d3 X1 X2 X3 K a0 a1 b0 b1 c0 c1 : ℕ} {lam : ℕ → ℕ} {r : ℕ → ℕ → ℕ} (h : ∀ a b' c, a0 ≤ a → a < a1 → b0 ≤ b' → b' < b1 → c0 ≤ c → c < c1 →
      2147483648 + 8 * r a (52 * b' + c) ≤ bv m nu (tb.getD a tb0) (52 * b' + c) +
      (d1 * dg B (tb.getD a tb0).v1 (52 * b' + c) + (d2 * dg B (tb.getD a tb0).v2 (52 * b' + c) + (d3 * dg B (tb.getD a tb0).v3 (52 * b' + c) +
        (dg B X2 b' + (dg B X3 c + K) + dg B X1 a)))))
    (pl : ∀ a, a0 ≤ a → a < a1 → PlnP lam b0 b1 c0 c1 (r a)) (cr : ∀ a, a0 ≤ a → a + 1 < a1 → CrsP lam b0 b1 c0 c1 (r a) (r (a + 1)) (lam a))
    {f1 f2 f3 : ℝ → ℝ} {o1 o2 o3 l1 l2 l3 : ℝ} {i j k : ℕ} (ha : a0 ≤ i ∧ i + 1 < a1) (hb : b0 ≤ j ∧ j + 1 < b1) (hc : c0 ≤ k ∧ k + 1 < c1)
    (hn : a1 ≤ n ∧ b1 ≤ n ∧ c1 ≤ n) (hv : lv S T (i + 1) (j + 1) (k + 1) = true)
    (S1 : SideQ L i f1 (fun a => (dg B X1 a : ℝ) / 2 ^ 26 - o1) (m / 2 ^ 10) (quoC L (uL n nu hats) far i) l1)
    (S2 : SideQ L j f2 (fun a => (dg B X2 a : ℝ) / 2 ^ 26 - o2) (m / 2 ^ 10) (quoC L (uL n nu hats) far j) l2)
    (S3 : SideQ L k f3 (fun a => (dg B X3 a : ℝ) / 2 ^ 26 - o3) (m / 2 ^ 10) (quoC L (uL n nu hats) far k) l3)
    (h1 : l1 ≤ (lam i : ℝ) / 2 ^ 26) (h2 : l2 ≤ (lam j : ℝ) / 2 ^ 26) (h3 : l3 ≤ (lam k : ℝ) / 2 ^ 26)
    {x y z : ℝ} (hx : x ∈ Set.Icc (pt L i) (pt L (i+1))) (hy : y ∈ Set.Icc (pt L j) (pt L (j+1))) (hz : z ∈ Set.Icc (pt L k) (pt L (k+1))) :
    (2147483648 - K : ℝ) / 2 ^ 26 - (o1 + o2 + o3) ≤ f1 x + f2 y + f3 z +
      (qp L (uL n nu hats) x y z + qp L (uL n nu hats) y x z + qp L (uL n nu hats) z x y) +
      ((m / 2 ^ 10 + d1 / 2 ^ 10) * angle x y z + (m / 2 ^ 10 + d2 / 2 ^ 10) * angle y x z + (m / 2 ^ 10 + d3 / 2 ^ 10) * angle z x y) := by
  have len := C.ax.len
  have n60 := C.n60
  have G := angGrid C.ax C.ang C.cr
  have q1 := quo_part C (U := uL n nu hats) (i := i) (j := j) (k := k) (by omega) (by omega) (by omega) hv
  have q2 := (quo_part C (U := uL n nu hats) (i := j) (j := i) (k := k) (by omega) (by omega) (by omega) (by rwa [lv_swap12])).swap
  have q3 := (quo_part C (U := uL n nu hats) (i := k) (j := i) (k := j) (by omega) (by omega) (by omega) (by rwa [lv_swap12, lv_swap23])).rot
  have HP := (q1.add q2).add q3
  simp only [zero_add, add_zero] at HP
  -- the conditions in real numbers
  have cs : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => Nat.cast_le.mpr h
  have H : HalfP (fun a b c => (2147483648 - K : ℝ) / 2 ^ 26 - (o1 + o2 + o3) + (r a (52 * b + c) : ℝ) / 2 ^ 23) i j k ((2147483648 - K : ℝ) / 2 ^ 26 - (o1 + o2 + o3)) l1 l2 l3 := by
    have rg : ∀ {n0 n1 a i : ℕ}, (n0 ≤ i ∧ i + 1 < n1) → (a = i ∨ a = i + 1) → n0 ≤ a ∧ a < n1 := fun h1 h2 => by omega
    refine ⟨fun a b c _ _ _ => ?_, fun b c hb' hc' => ?_, fun a c ha' hc' => ?_, fun a b ha' hb' => ?_, fun c hc' => ?_, fun b hb' => ?_, fun a ha' => ?_, ?_⟩
    · have : (0 : ℝ) ≤ (r a (52 * b + c) : ℝ) / 2 ^ 23 := by positivity
      linarith
    · have := cs ((cr i ha.1 ha.2).n b c (rg hb hb').1 (rg hb hb').2 (rg hc hc').1 (rg hc hc').2)
      push_cast at this; linarith
    · have := cs ((pl a (rg ha ha').1 (rg ha ha').2).b j c hb.1 hb.2 (rg hc hc').1 (rg hc hc').2)
      push_cast at this; linarith
    · have := cs ((pl a (rg ha ha').1 (rg ha ha').2).c b k (rg hb hb').1 (rg hb hb').2 hc.1 hc.2)
      push_cast at this; simp only [← add_assoc]; linarith
    · have := cs ((cr i ha.1 ha.2).b j c hb.1 hb.2 (rg hc hc').1 (rg hc hc').2)
      push_cast at this; linarith
    · have := cs ((cr i ha.1 ha.2).c b k (rg hb hb').1 (rg hb hb').2 hc.1 hc.2)
      push_cast at this; simp only [← add_assoc]; linarith
    · have := cs ((pl a (rg ha ha').1 (rg ha ha').2).q j k hb.1 hb.2 hc.1 hc.2)
      push_cast at this; simp only [← add_assoc]; linarith
    · have := cs ((cr i ha.1 ha.2).q j k hb.1 hb.2 hc.1 hc.2)
      push_cast at this; simp only [← add_assoc]; linarith
  refine face_half G (by positivity) (by positivity) (by positivity) (by positivity) (by omega) (by omega) (by omega) hv S1 S2 S3 HP H
    (fun a b c ha' hb' hc' => ?_) hx hy hz
  have an : a < n := by omega
  have bn : b < n := by omega
  have cn : c < n := by omega
  have t := h a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u : used S T a b c = true := used_iff.mpr ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, hv⟩
  have hd := C.ed a b c an bn cn u
  have hh := hats_sum (ns := nu) (C.eq a b c an bn cn u)
  unfold bv at t
  rw [C.ea a b c an bn cn, C.e1 a b c an bn cn, C.e2 a b c an bn cn, C.e3 a b c an bn cn, hd] at t
  have t := (Nat.cast_le (α := ℝ)).mpr t
  have hh := (Nat.cast_le (α := ℝ)).mpr hh
  beta_reduce
  rw [uL_get an, uL_get bn, uL_get cn]
  unfold vv
  push_cast at t hh ⊢
  linarith
end

/-- the window of a face -/
theorem winF_sound {L : Lay} {H4 : ℕ} (P : LayP L H4) {hs : Hs} {lam : ℕ → ℕ} (H : HsP hs lam) {b0 b1 c0 c1 u0 u1 w0 w1 : ℕ} (hb : b0 < b1) (hc : c0 < c1) (h1 : b1 ≤ 50) (h2 : c1 ≤ 50)
    (a0 : b0 ≤ u0) (a1 : u0 ≤ u1) (a2 : u1 ≤ b1) (e0 : w0 = if b0 < u0 then u0 - 1 else b0) (e1 : w1 = if u1 < b1 then u1 + 1 else b1) {f : Wf → Bool} (t : winF L hs b0 b1 c0 c1 u0 u1 w0 w1 (maskK L b0 b1 c0 c1) f = true) :
    ∃ w, f w = true ∧ WfP w lam b0 b1 u0 u1 c0 c1 w0 (w1 - w0) := by
  have t : frc (1664 * w0) (fun s => frc (2 ^ (1664 * (w1 - w0))) fun P => frc (2 ^ (1664 * (w1 - w0 - 1))) fun P1 =>
    frc (maskK L b0 b1 c0 c1 - maskK L u0 u1 c0 c1) fun Mo => frc ((maskK L b0 b1 c0 (c1 - 1) >>> s) % P) fun Mc => frc ((maskK L b0 b1 c0 c1 >>> s) % P) fun Mw => frc (Mw % P1) fun Mb => frc (Mc % P1) fun Mq =>
    frc (hs.O % P) fun O => frc (hs.Mx % P) fun Mx => frc (hs.H1 % P) fun H1 => frc ((hs.G >>> s) % P) fun G =>
    frc ((hs.HC >>> s) % P) fun HC => frc ((hs.HB >>> s) % P) fun HB => frc ((hs.HQ >>> s) % P) fun HQ => f ⟨Mo, s, P, Mw, Mc, Mb, Mq, O, Mx, H1, G, HC, HB, HQ⟩) = true := t
  simp only [frc_eq] at t
  have w01 : w0 < w1 ∧ b0 ≤ w0 ∧ w1 ≤ b1 := by rw [e0, e1]; split_ifs <;> omega
  obtain ⟨x1, x2, x3⟩ := w01
  have s32 : 1664 * w0 = 32 * (52 * w0) := by ring
  have p32 : ∀ m, 2 ^ (1664 * m) = B ^ (52 * m) := fun m => by rw [show 1664 * m = 32 * (52 * m) by ring, pow32]
  have fit : 52 * w0 + 52 * (w1 - w0) ≤ NL := by show _ ≤ 2600; omega
  have fit0 : 0 + 52 * (w1 - w0) ≤ NL := by omega
  have z0 : ∀ x : ℕ, x = x >>> (32 * 0) := fun x => by simp
  have lam1 := H.lt
  have tl := two_le lam1
  have ml : ∀ {p : ℕ → Prop} [DecidablePred p], ∀ i < NL, (if p i then 2147483648 else 0) < B := fun {p} _ i _ => by split_ifs <;> norm_num
  -- the masks in the window
  have mw : ∀ c, c ≤ 50 → c0 ≤ c → (maskK L b0 b1 c0 c >>> (32 * (52 * w0))) % B ^ (52 * (w1 - w0)) = mskW (w1 - w0) (w1 - w0) c0 c := fun c hc' hc0 => by
    rw [mask_eq P hb.le h1 hc0 hc', win_lanes ml fit]
    refine pk_congr fun t ht => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega] at h; omega
    · rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega]; omega
  have mb : ∀ c, c ≤ 50 → c0 ≤ c → (maskK L b0 b1 c0 c >>> (32 * (52 * w0))) % B ^ (52 * (w1 - w0 - 1)) = mskW (w1 - w0) (w1 - w0 - 1) c0 c := fun c hc' hc0 => by
    rw [mask_eq P hb.le h1 hc0 hc', win_lanes ml (by show _ ≤ 2600; omega)]
    unfold mskW
    rw [pk_extend (n := 52 * (w1 - w0 - 1)) (m := 52 * (w1 - w0)) (fun i hi => if_neg (by omega)) (by omega)]
    refine pk_congr fun t ht => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega] at h; omega
    · rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega]; omega
  have dv : 2 ^ (1664 * (w1 - w0 - 1)) ∣ 2 ^ (1664 * (w1 - w0)) := Nat.pow_dvd_pow 2 (by omega)
  refine ⟨_, t, ⟨?_, s32, p32 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, x2, by omega, fun b h3 h4 => ?_, fun b h3 h4 => ?_⟩⟩
  · show maskK L b0 b1 c0 c1 - maskK L u0 u1 c0 c1 = _
    rw [mask_eq P hb.le h1 hc.le h2, mask_eq P a1 (by omega) hc.le h2, pk_sub fun i _ => by split_ifs <;> omega]
    exact pk_congr fun t _ => by split_ifs <;> omega
  · show (maskK L b0 b1 c0 c1 >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) = _
    rw [s32, p32]; exact mw c1 h2 hc.le
  · show (maskK L b0 b1 c0 (c1 - 1) >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) = _
    rw [s32, p32]; exact mw (c1 - 1) (by omega) (by omega)
  · show (maskK L b0 b1 c0 c1 >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) % 2 ^ (1664 * (w1 - w0 - 1)) = _
    rw [Nat.mod_mod_of_dvd _ dv, s32, p32]; exact mb c1 h2 hc.le
  · show (maskK L b0 b1 c0 (c1 - 1) >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) % 2 ^ (1664 * (w1 - w0 - 1)) = _
    rw [Nat.mod_mod_of_dvd _ dv, s32, p32]; exact mb (c1 - 1) (by omega) (by omega)
  · show hs.O % 2 ^ (1664 * (w1 - w0)) = _
    rw [p32, H.O, z0 (pk B NL _), win_lanes (fun _ _ => by norm_num) fit0]
  · show hs.Mx % 2 ^ (1664 * (w1 - w0)) = _
    rw [p32, H.Mx, z0 (pk B NL _), win_lanes (fun _ _ => by norm_num) fit0]
  · show hs.H1 % 2 ^ (1664 * (w1 - w0)) = _
    rw [p32, H.H1, z0 (pk B NL _), win_lanes (fun _ _ => by norm_num) fit0]
  · show (hs.G >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) = _
    rw [s32, p32, H.G, win_lanes (fun i _ => by have := tl (i / 52); have := tl (i % 52); omega) fit]
    exact pk_congr fun t _ => by rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega]
  · show (hs.HC >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) = _
    rw [s32, p32, H.HC, win_lanes (fun i _ => by omega) fit]
    exact pk_congr fun t _ => by rw [show (52 * w0 + t) % 52 = t % 52 by omega]
  · show (hs.HB >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) = _
    rw [s32, p32, H.HB, win_lanes (fun i _ => by omega) fit]
    exact pk_congr fun t _ => by rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega]
  · show (hs.HQ >>> (1664 * w0)) % 2 ^ (1664 * (w1 - w0)) = _
    rw [s32, p32, H.HQ, win_lanes (fun i _ => by omega) fit]
    exact pk_congr fun t _ => by rw [show (52 * w0 + t) / 52 = w0 + t / 52 by omega, show (52 * w0 + t) % 52 = t % 52 by omega]
  · rw [e0, e1]; split_ifs <;> omega
  · rw [e0, e1]; split_ifs <;> omega

/-- **The test of a face.** -/
theorem facH_sound {L : Lay} {H4 : ℕ} (P : LayP L H4) {k5 : ℕ} (e5 : k5 = pk B 50 fun _ => 1) {hs : Hs} {lam : ℕ → ℕ} (H : HsP hs lam) {l : List Sm} (ll : l.length ≤ 50) {b v1 v2 v3 : ℕ → ℕ → ℕ}
    (S : ∀ a < l.length, SlP (slOf (l.getD a sm0)) (b a) (v1 a) (v2 a) (v3 a) ∧ (l.getD a sm0).c = 32 * a) {d XX lo hi : ℕ} {f : Fa} {K wn : ℕ} (hK : K < 2147483648)
    {X1 X2 X3 : ℕ} (e1 : v32 XX (xb f.e1 f.s1) = X1) (e2 : v32 XX (xb f.e2 f.s2) = X2) (e3 : v32 XX (xb f.e3 f.s3) = X3)
    (l1 : X1 < B ^ 50 ∧ ∀ j < 50, dg B X1 j < 268435456) (l2 : X2 < B ^ 50 ∧ ∀ j < 50, dg B X2 j < 268435456) (l3 : X3 < B ^ 50 ∧ ∀ j < 50, dg B X3 j < 268435456)
    (r2 : l8 hi f.e2 ≤ 50) (r3 : l8 hi f.e3 ≤ 50) (h : facH L k5 hs l d XX lo hi (fqA f) K wn = true) :
    ∃ r : ℕ → ℕ → ℕ, (∀ a b' c, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → l8 lo f.e2 ≤ b' → b' < l8 hi f.e2 → l8 lo f.e3 ≤ c → c < l8 hi f.e3 →
      2147483648 + 8 * r a (52 * b' + c) ≤ b a (52 * b' + c) + (ln d f.x1 * v1 a (52 * b' + c) + (ln d f.x2 * v2 a (52 * b' + c) + (ln d f.x3 * v3 a (52 * b' + c) +
        (dg B X2 b' + (dg B X3 c + K) + dg B X1 a))))) ∧
      (∀ a, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → PlnP lam (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3) (r a)) ∧
      ∀ a, l8 lo f.e1 ≤ a → a + 1 < l8 hi f.e1 → CrsP lam (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3) (r a) (r (a + 1)) (lam a) := by
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = b8 wn 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = b8 wn 8 := ⟨_, rfl⟩
  have h : frc (ln d f.x1) (fun d1 => frc (ln d f.x2) fun d2 => frc (ln d f.x3) fun d3 => (Nat.ble (d1 + (d2 + d3)) 1024 && Nat.ble 2097152 K) &&
    frc (l8 lo f.e1) fun a0 => frc (l8 hi f.e1 - a0) fun k => frc (l8 lo f.e2) fun b0 => frc (l8 hi f.e2) fun b1 => frc (l8 lo f.e3) fun c0 => frc (l8 hi f.e3) fun c1 => frc (b8 wn 0) fun u0 => frc (b8 wn 8) fun u1 =>
      ((Nat.blt b0 b1 && Nat.blt c0 c1) && (Nat.ble b0 u0 && (Nat.ble u0 u1 && Nat.ble u1 b1))) &&
      frc (matK L (v32 XX (xb f.e2 f.s2)) (v32 XX (xb f.e3 f.s3)) (K - 1048576) - hs.G) fun C => frc ((v32 XX (xb f.e1 f.s1) + 1048576 * k5) - 2 * hs.V) fun X => frc (maskK L b0 b1 c0 c1) fun M =>
        winF L hs b0 b1 c0 c1 u0 u1 (cond (Nat.blt b0 u0) (u0 - 1) b0) (cond (Nat.blt u1 b1) (u1 + 1) b1) M fun w =>
          drpF (fun l => runF (farF M hs.O C d1 d2 d3 X) (fun f n l => cloF hs.O C d1 d2 d3 X hs.V hs.LV w f n l false 0 0 0 0 0) (b8 wn 16) k (wn >>> 24) 0 l) a0 l) = true := h
  simp only [frc_eq, Bool.and_eq_true] at h
  rw [← hu0, ← hu1] at h
  obtain ⟨⟨hd, k2⟩, ⟨⟨hb, hc⟩, y0, y1, y2⟩, h⟩ := h
  have hb : l8 lo f.e2 < l8 hi f.e2 := Nat.le_of_ble_eq_true hb
  have hc : l8 lo f.e3 < l8 hi f.e3 := Nat.le_of_ble_eq_true hc
  have hd := and_ble.mp hd
  have k2 := and_ble.mp k2
  have cd : ∀ a b x y : ℕ, cond (Nat.blt a b) x y = if a < b then x else y := fun a b x y => by
    by_cases h : a < b
    · rw [if_pos h, show Nat.blt a b = true from Nat.ble_eq_true_of_le h]; rfl
    · rw [if_neg h, show Nat.blt a b = false by
        cases e : Nat.blt a b
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true e) h]; rfl
  obtain ⟨w, h, WP⟩ := winF_sound P H hb hc r2 r3 (and_ble.mp y0) (and_ble.mp y1) (and_ble.mp y2) (cd ..) (cd ..) h
  rw [e1, e2, e3] at h
  obtain ⟨g1, g2⟩ := drpF_sound h
  have q : ∀ {X : ℕ}, X < B ^ 50 → (∀ j < 50, dg B X j < 268435456) → ∀ i, dg B X i < 268435456 := fun {X} h1 h2 i => by
    rcases lt_or_ge i 50 with hi | hi
    · exact h2 i hi
    · rw [dg_big h1 hi]; norm_num
  have q1 := q l1.1 l1.2
  have q2 := q l2.1 l2.2
  have q3 := q l3.1 l3.2
  have tl := two_le H.lt
  -- the numbers of a slab
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ → ℕ, N = fun a t => b a t + (ln d f.x1 * v1 a t + (ln d f.x2 * v2 a t + (ln d f.x3 * v3 a t + (dg B X2 (t / 52) + (dg B X3 (t % 52) + K) + dg B X1 a)))) := ⟨_, rfl⟩
  have Nl : ∀ a < l.length, ∀ t < NL, N a t < B := fun a ha t ht => by
    obtain ⟨Sa, -⟩ := S a ha
    have x1 : ln d f.x1 * v1 a t ≤ ln d f.x1 * 262143 := Nat.mul_le_mul_left _ (by have := Sa.l1 t ht; omega)
    have x2 : ln d f.x2 * v2 a t ≤ ln d f.x2 * 262143 := Nat.mul_le_mul_left _ (by have := Sa.l2 t ht; omega)
    have x3 : ln d f.x3 * v3 a t ≤ ln d f.x3 * 262143 := Nat.mul_le_mul_left _ (by have := Sa.l3 t ht; omega)
    have := Sa.lb t ht
    have := q1 a
    have := q2 (t / 52)
    have := q3 (t % 52)
    rw [hN]; simp only; omega
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ, T = fun a t => b a t + (ln d f.x1 * v1 a t + (ln d f.x2 * v2 a t + (ln d f.x3 * v3 a t +
    ((dg B X2 (t / 52) + (dg B X3 (t % 52) + (K - 1048576)) - (two lam (t / 52) + (two lam (t % 52) + 8))) + (dg B X1 a + 1048576 - 2 * two lam a))))) := ⟨_, rfl⟩
  have TN : ∀ a t, T a t + (two lam (t / 52) + (two lam (t % 52) + 8) + 2 * two lam a) = N a t := fun a t => by
    have := tl a; have := tl (t / 52); have := tl (t % 52)
    rw [hT, hN]; simp only; omega
  have eX : (X1 + 1048576 * k5) - 2 * hs.V = pk B 50 fun a => dg B X1 a + 1048576 - 2 * two lam a := by
    rw [e5, H.V0]; nth_rewrite 1 [← pk_dg l1.1]
    rw [pk_mul, pk_mul, pk_add, pk_sub fun i _ => by have := tl i; omega]
  have Tv : ∀ a < l.length, slK hs.O (matK L X2 X3 (K - 1048576) - hs.G) (ln d f.x1) (ln d f.x2) (ln d f.x3) ((X1 + 1048576 * k5) - 2 * hs.V) (l.getD a sm0) = pk B NL (T a) := fun a ha => by
    obtain ⟨Sa, ca⟩ := S a ha
    have x : b32 ((X1 + 1048576 * k5) - 2 * hs.V) (l.getD a sm0).c = dg B X1 a + 1048576 - 2 * two lam a := by
      rw [ca, eX]; show (_ >>> (32 * a)) % B = _
      have := dg_pk (b := B) (n := 50) (f := fun a => dg B X1 a + 1048576 - 2 * two lam a) (fun i _ => by have := q1 i; omega) (i := a) (by omega)
      unfold dg at this ⊢
      rw [Nat.shiftRight_eq_div_pow, pow32]; exact this
    show (l.getD a sm0).b + (ln d f.x1 * (l.getD a sm0).v1 + (ln d f.x2 * (l.getD a sm0).v2 + (ln d f.x3 * (l.getD a sm0).v3 + ((matK L X2 X3 (K - 1048576) - hs.G) + b32 _ (l.getD a sm0).c * hs.O)))) = _
    rw [x, mat_eq P (vecOK_of P l2.1 l2.2) (vecOK_of P l3.1 l3.2), H.G, pk_sub (fun i _ => by have := tl (i / 52); have := tl (i % 52); omega), H.O, show (l.getD a sm0).b = pk B NL (b a) from Sa.eb,
      show (l.getD a sm0).v1 = pk B NL (v1 a) from Sa.e1, show (l.getD a sm0).v2 = pk B NL (v2 a) from Sa.e2, show (l.getD a sm0).v3 = pk B NL (v3 a) from Sa.e3, pk_mul, pk_mul, pk_mul, pk_mul,
      pk_add, pk_add, pk_add, pk_add, pk_add, hT]
    exact pk_congr fun i _ => by simp only [mul_one]
  have lt := H.lt
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ → ℕ, n = fun a t => if a < l.length ∧ t < NL then N a t else 0 := ⟨_, rfl⟩
  have nN : ∀ a < l.length, ∀ t < NL, n a t = N a t := fun a ha t ht => by rw [hn]; exact if_pos ⟨ha, ht⟩
  have D : SlD lam hs.O (matK L X2 X3 (K - 1048576) - hs.G) (ln d f.x1) (ln d f.x2) (ln d f.x3) ((X1 + 1048576 * k5) - 2 * hs.V) hs.V hs.LV l n T lam (two lam) :=
    ⟨Tv, fun i hi t ht => (TN i t).trans (nN i hi t ht).symm, fun i hi => by rw [(S i hi).2]; exact H.LV _, fun i hi => by rw [(S i hi).2]; exact H.V _, fun i t => by
      rw [hn]; simp only
      split_ifs with c
      · exact Nl _ c.1 t c.2
      · norm_num, lt, fun i => (le_two lam i).1, fun i => (le_two lam i).2⟩
  have eM : maskK L (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3) = msk (l8 lo f.e2) (l8 hi f.e2) 0 0 (l8 lo f.e3) (l8 hi f.e3) := by
    rw [mask_eq P hb.le r2 hc.le r3]
    exact pk_congr fun t _ => if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  rw [eM] at g2
  obtain ⟨g3, g4, g5, -⟩ := runF_sound D WP lt g1 g2
  refine ⟨fun a => exc (n a), fun a b' c h1 h2 h3 h4 h5 h6 => ?_, fun a h1 h2 => (g4 a h1 (by omega)).2, fun a h1 h2 => g5 a h1 (by omega)⟩
  have := (g4 a h1 (by omega)).1 b' c h3 h4 h5 h6
  have tt : 52 * b' + c < NL := by show _ < 2600; omega
  have en := nN a (by omega) _ tt
  have := exc_le this (by rw [en]; exact Nl a (by omega) _ tt)
  rw [en] at this
  refine this.trans (le_of_eq ?_)
  rw [hN]; simp only [show (52 * b' + c) / 52 = b' by omega, show (52 * b' + c) % 52 = c by omega]
theorem facsH_sound {L : Lay} {k5 : ℕ} {hs : Hs} {l : List Sm} {d XX lo hi tu Ks : ℕ} {f : ℕ → Bool} : ∀ {F : List Fd} {i s : ℕ}, facsH L k5 hs l d XX lo hi tu Ks f (qF F i) s = true →
    f (s + ∑ k ∈ Finset.range F.length, ln Ks (i + k)) = true ∧ ∀ k < F.length, ∃ t wn, facH L k5 hs l d XX lo hi (fqA (turn (F.getD k ⟨0, 0, 0, 0, 0, 0, false, false, false⟩) t 0)) (ln Ks (i + k)) wn = true := by
  intro F
  induction F with
  | nil => intro i s h; have h : f s = true := h; exact ⟨by simpa using h, fun k hk => by simp at hk⟩
  | cons q F ih =>
    intro i s h
    have h : (trnF ⟨fqA (turn q 0 0), fqA (turn q 1 0), fqA (turn q 2 0), 32 * i, 2 * i⟩ (fun q' => facH L k5 hs l d XX lo hi q' (ln Ks i) ((tu >>> (68 + 36 * (2 * i))) % 4722366482869645213696)) (Nat.mod (tu >>> (2 * i)) 4) &&
      facsH L k5 hs l d XX lo hi tu Ks f (qF F (i + 1)) (s + ln Ks i)) = true := h
    rw [Bool.and_eq_true, trnF_eq] at h
    obtain ⟨i1, i2⟩ := ih h.2
    refine ⟨?_, fun k hk => ?_⟩
    · rw [List.length_cons, Finset.sum_range_succ', add_zero, add_comm (∑ k ∈ _, _), ← add_assoc]
      refine Eq.trans (congrArg f (congrArg (s + ln Ks i + ·) (Finset.sum_congr rfl fun k _ => ?_))) i1
      rw [show i + (k + 1) = i + 1 + k by ring]
    · cases k with
      | zero => exact ⟨_, _, by simpa using h.1⟩
      | succ k =>
        obtain ⟨t, wn, ht⟩ := i2 k (by simpa using hk)
        exact ⟨t, wn, by rw [show i + (k + 1) = i + 1 + k by ring]; simpa using ht⟩

/-! ### The leaf -/
theorem SideQ.mono {L : List Nd} {i : ℕ} {f : ℝ → ℝ} {β : ℕ → ℝ} {Λ d ℓ ℓ' : ℝ} (h : SideQ L i f β Λ d ℓ) (l : ℓ ≤ ℓ') : SideQ L i f β Λ d ℓ' := by
  obtain ⟨v, c, M, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨v, c, M, h1, h2, h3, h4.trans l, h5, h6⟩

/-- The test with any test `FF` of the faces and a function `e` for the right side of the final inequality. -/
def leafGH (c : Cq) (k : Hk) (h : Hq) (Bs : List Bq) (lo hi : ℕ) (l : Lq) (FF : List Sm → ℕ → (ℕ → Bool) → Bool) (e : ℕ → ℕ) : Bool :=
  headH c k hi l && balS (fun a1 b1 a2 k0 => matsF c l a1 b1 a2 fun S => outsF c.og S l.ks (fun sN =>
    frc (shF c.sc l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 l.l l.l') fun sh => edgH c.eg c.sc k.O5 sh S l.tr (fun X => frc X fun X => noB X c.hX &&
      basF c.H30 l.m l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 (fun sl => FF sl X (fun sK =>
        Nat.ble ((((c.U2 + k0) + sK * 16777216) + diagS S.h * 16777216) + c.P2 * (19 * l.m + sum19 l.d)) (e (sN * 524288 + c.os)))) c.tq) h.E l.kn lo hi 0) h.N 0)
    (List.zip l.mu Bs) 0 0 0 0 0

set_option maxRecDepth 20000 in
theorem leafH_G (c : Cq) (k : Hk) (h : Hq) (Bs : List Bq) (lo hi : ℕ) (l : Lq) : leafH c k h Bs lo hi l = leafGH c k h Bs lo hi l (fun sl X f => frc (lamH c.sc k l.m l.l') fun LV => hsOf c.LL k LV fun hs =>
  facsH c.LL k.O5 hs sl l.d X lo hi l.tu l.Ks f h.F 0) (fun x => x) := rfl

/-- **What the tests before the faces prove**: coefficients `σ`, transfers `tr` of the edges, the vectors `a1`, `a2` of their sides, slabs `sl`. -/
structure LeafH (φ : ℕ → ℝ → ℝ) (far n' : ℕ) (L : List Nd) (hats : List ℕ) (p : ℕ → ℝ) (s0 o1 o2 oc : ℕ) (q : Cq) (kk : Hk) (h : Hd) (lo hi : ℕ) (l : Lq) (Bs : List Bq) (D E F : Bq → ℕ → ℕ → ℕ)
    (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ) (X : ℕ) (sl : List Sm) : Prop where
  sv : ∀ k < 6, ∀ i < 19, ∀ j < 19, (σ k i j : ℤ) = gmF (colsF l k) i j + offF o1 o2 k + balA D E F (List.zip l.mu Bs) k i j
  out : ∀ k < h.N.length, ∀ t : ℝ, p 0 ≤ t → t ≤ p n' → ((ln l.ks k * 262144 : ℕ) : ℝ) / 2 ^ 50 ≤
    (√(2 - 2 * t))⁻¹ - ser φ (hh o1 o2 fun j => σ j (h.N.getD k (0, 0)).1 (h.N.getD k (0, 0)).2) t
  tr0 : ∀ e < 51, ∀ g : ℕ → ℕ, tv l.kn l.tr 0 e = pk B 50 g → (∀ j < 50, g j < 268435456) → ∀ j < 50, tr e j = (2 * g j - 65535 * s0) / 2 ^ 27
  sd : ∀ e < 51, ∀ (s : Bool) (i : ℕ), i + 1 < L.length → l8 lo e ≤ i → i + 1 < l8 hi e →
    SideQ L i (fun u => side φ L (hh o1 o2 fun j => σ j (h.E.getD e (0, 0)).1 (h.E.getD e (0, 0)).2) (uL 50 (nuL l) hats) u + plf L (st s (tr e)) u)
      (fun a => (dg B (cond s (a1 e) (a2 e)) a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (l.m / 2 ^ 10) (quoC L (uL 50 (nuL l) hats) far i) ((dg B (lamH q.sc kk l.m l.l') i : ℝ) / 2 ^ 26)
  V1 : lamH q.sc kk l.m l.l' < B ^ 50
  V2 : ∀ a, dg B (lamH q.sc kk l.m l.l') a ≤ 131072
  V3 : dg B (lamH q.sc kk l.m l.l') 49 = 0
  vX : ∀ e < 51, ∀ s, v32 X (xb e s) = cond s (a1 e) (a2 e)
  dX : ∀ e < 51, ∀ s, cond s (a1 e) (a2 e) < B ^ 50 ∧ ∀ j < 50, dg B (cond s (a1 e) (a2 e)) j < 268435456
  sl1 : sl.length = 50
  SL : ∀ a < sl.length, SlP (slOf (sl.getD a sm0)) (bv l.m (nuL l) ((q.tq.map tbOf).getD a tb0)) (dg B ((q.tq.map tbOf).getD a tb0).v1) (dg B ((q.tq.map tbOf).getD a tb0).v2)
    (dg B ((q.tq.map tbOf).getD a tb0).v3) ∧ (sl.getD a sm0).c = 32 * a
  h60 : ∀ e < 51, l8 hi e ≤ 50
  Kl : ∀ k < 34, ln l.Ks k < 2147483648

theorem leafGH_sound {φ : ℕ → ℝ → ℝ} {Kc far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP φ Kc far n' L R hats p s0 o1 o2 oc q) {kk : Hk} (Hk : HkP kk)
    (ee : ∀ i, i + 1 < L.length → dg B q.sc.E i = (iv L i).e)
    {h : Hd} (hE : ∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (hN : ∀ p ∈ h.N, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (lE : h.E.length = 51)
    {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} (hb : ∀ x ∈ List.zip l.mu Bs, BqP x.2 (D x.2) (E x.2) (F x.2)) {FF : List Sm → ℕ → (ℕ → Bool) → Bool} {e0 : ℕ → ℕ}
    (t : leafGH q kk (hqOf h) Bs lo hi l FF e0 = true) :
    ∃ (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ) (X : ℕ) (sl : List Sm), LeafH φ far n' L hats p s0 o1 o2 oc q kk h lo hi l Bs D E F σ tr a1 a2 X sl ∧
      ∃ f : ℕ → Bool, FF sl X f = true ∧ ∀ s, f s = true →
        q.U2 + ((List.zip l.mu Bs).map fun p => p.1 * p.2.k).sum + s * 16777216 + (∑ i ∈ Finset.range 19, ht fun k => σ k i i) * 16777216 +
          q.P2 * (19 * l.m + ∑ i ∈ Finset.range 19, ln l.d i) ≤ e0 ((∑ k ∈ Finset.range h.N.length, ln l.ks k) * 524288 + q.os) := by
  obtain ⟨X, E', S', T', D', V', A', Q', R', C⟩ := P.cube
  obtain ⟨H4, lay⟩ := P.lay
  obtain ⟨bb, hk, gk, cd, sc⟩ := P.sc
  obtain ⟨V, Q, iv, ic, la, lb, OR, OG⟩ := P.og
  unfold leafGH headH at t
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨m1, n1, ⟨b1, b2⟩, k1, los⟩, t⟩ := t
  have m1 := and_ble.mp m1
  have n1 : ht (six l.n0 l.n1 l.n2 l.n3 l.n4 l.n5) ≤ 1024 := and_ble.mp n1
  rw [P.h7] at b1 b2
  have hi60 := hi_le b1 (by have := b2; rw [P.t67] at this; exact this)
  have los := losH_sound sc Hk m1 los
  have ee' : ∀ i, i + 1 < L.length → cd i = (CAP.Face.iv L i).e := fun i hi => by
    rw [← ee i hi, sc.E, dg_pk (fun j hj => (sc.e1 j hj).trans_lt (by norm_num)) (by have := P.len; omega)]
  obtain ⟨w1, w2, w3, w4⟩ := lamH_sound sc Hk los
  have Kl : ∀ k < 34, ln l.Ks k < 2147483648 := fun k hk => by
    rw [noB_iff, P.hK] at k1
    have w : (2 : ℕ) ^ 32 = B := by norm_num
    have := zero_dg (w := 32) (by norm_num) (n := 34) (x := l.Ks) (h := fun _ => 2147483648) (fun _ _ => by norm_num) (by rw [w]; exact k1) k hk
    rw [w] at this
    rw [ln_dg']; exact lt_of_high (w := 32) (k := 31) (by norm_num) (by rw [w]; exact dg_lt (by norm_num) _ _) this
  -- balls and matrices
  obtain ⟨bn, t⟩ := balS_sound t
  simp only [zero_add] at bn t
  rw [sum_mt (g := Bq.d1) (D := D) fun x hx => (hb x hx).d1, sum_mt (g := Bq.e1) (D := E) fun x hx => (hb x hx).e1, sum_mt (g := Bq.d2) (D := F) fun x hx => (hb x hx).d2] at t
  have z0 : ∀ (G : Bq → ℕ → ℕ → ℕ), (∀ x ∈ (List.zip l.mu Bs), ∀ i, G x.2 i 19 = 0) → ∀ i, ((List.zip l.mu Bs).map fun p => p.1 * G p.2 i 19).sum = 0 := fun G hG i =>
    List.sum_eq_zero fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [hG y hy i, mul_zero]
  obtain ⟨S, σ, t, SP, sv⟩ := matsF_sound P.mc rfl P.e1 P.e2 P.h1 P.h2 (sum_lt4 (fun x hx => (hb x hx).lD) bn) (sum_lt4 (fun x hx => (hb x hx).lE) bn) (sum_lt4 (fun x hx => (hb x hx).lF) bn)
    (z0 D fun x hx => (hb x hx).zD) (z0 E fun x hx => (hb x hx).zE) (z0 F fun x hx => (hb x hx).zF) t
  -- outer pairs
  obtain ⟨t, out⟩ := outsF_sound t
  simp only [zero_add] at t out
  rw [frc_eq, shF_eqH sc los n1] at t
  -- edges
  have hU : ∀ a < 50, (uL 50 (nuL l) hats).getD a 0 = 1024 * dt (six l.n0 l.n1 l.n2 l.n3 l.n4 l.n5) fun k => ln (hats.getD k 0) a := fun a ha => by
    rw [uL_get ha]
    have := P.hl
    match hats, this with
    | [h0, h1, h2, h3, h4, h5], _ => simp [nuL, du, dt, six]
  obtain ⟨A, t, ed⟩ := edgH_sound sc P.T P.len rfl P.ho P.eg SP los ee' n1 hU Hk.O5 hE t
  rw [frc_eq, Bool.and_eq_true] at t
  obtain ⟨dig, t⟩ := t
  rw [pow_zero, one_mul, zero_add, lE] at dig t
  rw [lE] at ed
  have Al : ∀ i < 51, A i < B ^ 100 := fun i hi => by
    obtain ⟨a1, a2, x, e, l1, l2, -⟩ := ed i hi
    rw [e, B120]
    calc a1 + B ^ 50 * a2 < B ^ 50 + B ^ 50 * a2 := by omega
      _ = B ^ 50 * (a2 + 1) := by ring
      _ ≤ B ^ 50 * B ^ 50 := Nat.mul_le_mul_left _ l2
  have dg28 := digits_all Al rfl P.hX dig
  choose! a1 a2 ae al1 al2 ad1 ad2 aP using fun i (hi : i < 51) => edB_digits P.T.ax P.len P.eg.s1 (ed i hi) (dg28 i hi)
  choose! tr htr tr0 using fun i (hi : i < 51) => aP i hi
  -- slabs
  have tb : ∀ x ∈ q.tq, TbP (tbOf x) 6 := fun x hx => by have := C.ok (tbOf x) (List.mem_map_of_mem hx); rwa [P.hl] at this
  obtain ⟨sl, t, sl1, sl2⟩ := basF_sound P.h30 m1 n1 tb t
  rw [P.tl] at sl1
  refine ⟨σ, tr, a1, a2, _, sl, ⟨fun k hk i hi j hj => sv k hk i hi j hj, fun k hk t h0 h1 => ?_, fun e he => tr0 e he, fun e he s i hi c1 c2 => ?_, w1, w2, w3, fun e he s => v32_eq Al he (ae e he) (al1 e he) (al2 e he) s,
    fun e he s => ?_, sl1, fun a ha => ?_, hi60, Kl⟩, _, t, fun s hs => ?_⟩
  · have o := out k hk
    obtain ⟨p1, p2, p3⟩ := hN (h.N.getD k (0, 0)) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    have : ln l.ks k < B := Nat.mod_lt _ (by norm_num)
    exact outF_sound OR P.n0 OG SP p1 p2 p3 (by omega) o h0 h1
  · have nl : ((dg B l.l' i : ℝ) - l.m * cd i) / 2 ^ 40 ≤ (dg B (lamH q.sc kk l.m l.l') i : ℝ) / 2 ^ 26 := by
      have i49 : i < 49 := by have := P.len; omega
      have := w4 i i49
      have c := los.e i (by omega)
      have : ((dg B l.l' i : ℕ) : ℝ) ≤ ((16384 * dg B (lamH q.sc kk l.m l.l') i + l.m * cd i : ℕ) : ℝ) := by exact_mod_cast (by omega : dg B l.l' i ≤ 16384 * dg B (lamH q.sc kk l.m l.l') i + l.m * cd i)
      push_cast at this; linarith
    cases s
    · exact ((htr e he i hi ⟨c1, c2⟩).2).mono nl
    · exact ((htr e he i hi ⟨c1, c2⟩).1).mono nl
  · cases s
    · exact ⟨al2 e he, ad2 e he⟩
    · exact ⟨al1 e he, ad1 e he⟩
  · have g : (q.tq.map tbOf).getD a tb0 = tbOf (q.tq.getD a tq0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P.tl]; omega)]; rfl
    obtain ⟨s1, s2⟩ := sl2 a ha
    rw [g]
    exact ⟨s1, by rw [s2, P.tc a (by omega)]⟩
  · -- the final test
    have t := and_ble.mp hs
    have dS : diagS S.h = ∑ i ∈ Finset.range 19, ht fun k => σ k i i := by
      have : ∀ i < 19, lnS S.h (1344 * i) = ht fun k => σ k i i := fun i hi => by
        rw [SP.h, show 1344 * i = 64 * (20 * i + i) by ring]
        exact lnS_mt (fun i _ j _ => by
          have := SP.lt 0 i j; have := SP.lt 1 i j; have := SP.lt 2 i j; have := SP.lt 3 i j; have := SP.lt 4 i j; have := SP.lt 5 i j; omega) hi (by omega)
      rw [← Finset.sum_congr rfl fun i hi => this i (Finset.mem_range.mp hi)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagS, Nat.add_eq]; ring
    have sD : sum19 l.d = ∑ i ∈ Finset.range 19, ln l.d i := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, sum19, Nat.add_eq]
      show ln l.d 0 + (ln l.d 1 + (ln l.d 2 + (ln l.d 3 + (ln l.d 4 + (ln l.d 5 + (ln l.d 6 + (ln l.d 7 + (ln l.d 8 + (ln l.d 9 + (ln l.d 10 + (ln l.d 11 + (ln l.d 12 +
        (ln l.d 13 + (ln l.d 14 + (ln l.d 15 + (ln l.d 16 + (ln l.d 17 + ln l.d 18))))))))))))))))) = _
      ring
    rw [dS, sD] at t
    exact t

/-- **A face**, from the conditions of the second order in a box. -/
theorem LeafH.face {φ : ℕ → ℝ → ℝ} {Kc far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} {kk : Hk} (P : CqP φ Kc far n' L R hats p s0 o1 o2 oc q)
    {h : Hd} (lE : h.E.length = 51) {lo0 hi0 : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} {σ : ℕ → ℕ → ℕ → ℕ} {tr : ℕ → ℕ → ℝ} {a1 a2 : ℕ → ℕ} {X : ℕ} {sl : List Sm}
    (G : LeafH φ far n' L hats p s0 o1 o2 oc q kk h lo0 hi0 l Bs D E F σ tr a1 a2 X sl) {f : Fa} (f1 : f.e1 < 51) (f2 : f.e2 < 51) (f3 : f.e3 < 51) {lo hi K : ℕ}
    (sub : ∀ e < 51, l8 lo0 e ≤ l8 lo e ∧ l8 hi e ≤ l8 hi0 e) (hi60 : ∀ e < 51, l8 hi e ≤ 50)
    (hK : K < 2147483648) {r : ℕ → ℕ → ℕ} (node : ∀ a b' c, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → l8 lo f.e2 ≤ b' → b' < l8 hi f.e2 → l8 lo f.e3 ≤ c → c < l8 hi f.e3 →
      2147483648 + 8 * r a (52 * b' + c) ≤ bv l.m (nuL l) ((q.tq.map tbOf).getD a tb0) (52 * b' + c) + (ln l.d f.x1 * dg B ((q.tq.map tbOf).getD a tb0).v1 (52 * b' + c) +
        (ln l.d f.x2 * dg B ((q.tq.map tbOf).getD a tb0).v2 (52 * b' + c) + (ln l.d f.x3 * dg B ((q.tq.map tbOf).getD a tb0).v3 (52 * b' + c) +
          (dg B (cond f.s2 (a1 f.e2) (a2 f.e2)) b' + (dg B (cond f.s3 (a1 f.e3) (a2 f.e3)) c + K) + dg B (cond f.s1 (a1 f.e1) (a2 f.e1)) a)))))
    (pl : ∀ a, l8 lo f.e1 ≤ a → a < l8 hi f.e1 → PlnP (dg B (lamH q.sc kk l.m l.l')) (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3) (r a))
    (cr : ∀ a, l8 lo f.e1 ≤ a → a + 1 < l8 hi f.e1 → CrsP (dg B (lamH q.sc kk l.m l.l')) (l8 lo f.e2) (l8 hi f.e2) (l8 lo f.e3) (l8 hi f.e3) (r a) (r (a + 1)) (dg B (lamH q.sc kk l.m l.l') a)) :
    FaceP φ L (uL 50 (nuL l) hats) ((Kc : ℝ) / 100000000) l.m l.d (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)
      (fun e => hh o1 o2 fun j => σ j (edAt (edsK lo hi h.E 0 [] []) e).y (edAt (edsK lo hi h.E 0 [] []) e).z) tr (edsK lo hi h.E 0 [] []) { f with k := 2147483648 - K } := by
  obtain ⟨X, E', S', T', D', V', A', Q', R', C⟩ := P.cube
  have ge := edsK_all lE lo hi
  have sd : ∀ e < 51, ∀ (s : Bool) (i : ℕ), i + 1 < L.length → l8 lo e ≤ i → i + 1 < l8 hi e →
      SideQ L i (fun u => side φ L (hh o1 o2 fun j => σ j (edAt (edsK lo hi h.E 0 [] []) e).y (edAt (edsK lo hi h.E 0 [] []) e).z) (uL 50 (nuL l) hats) u + plf L (st s (tr e)) u)
        (fun a => (dg B (cond s (a1 e) (a2 e)) a : ℝ) / 2 ^ 26 - (oc / 2 ^ 50 + 65535 * s0 / 2 ^ 27)) (l.m / 2 ^ 10) (quoC L (uL 50 (nuL l) hats) far i) ((dg B (lamH q.sc kk l.m l.l') i : ℝ) / 2 ^ 26) := fun e he s i hi c1 c2 => by
    rw [(ge e he).1, (ge e he).2.1]; exact G.sd e he s i hi ((sub e he).1.trans c1) (c2.trans_le (sub e he).2)
  intro x y z hx hy hz x1 y1 z1 c1 c2 c3
  obtain ⟨i, i0, ih1, ix⟩ := hx
  obtain ⟨j, j0, jh1, jy⟩ := hy
  obtain ⟨k', k0, kh1, kz⟩ := hz
  simp only at i0 ih1 j0 jh1 k0 kh1
  rw [(ge _ f1).2.2.1] at i0
  rw [(ge _ f1).2.2.2] at ih1
  rw [(ge _ f2).2.2.1] at j0
  rw [(ge _ f2).2.2.2] at jh1
  rw [(ge _ f3).2.2.1] at k0
  rw [(ge _ f3).2.2.2] at kh1
  have r1 := hi60 _ f1
  have r2 := hi60 _ f2
  have r3 := hi60 _ f3
  have len := P.len
  have lv := C.ax.live (i := i) (j := j) (k := k') (by omega) (by omega) (by omega) ix jy kz x1 y1 z1 c1 c2 c3
  have r := cube_faceH C (by rw [P.hl]; rfl) node pl cr (i := i) (j := j) (k := k') ⟨i0, ih1⟩ ⟨j0, jh1⟩ ⟨k0, kh1⟩ ⟨r1, r2, r3⟩ lv
    (sd f.e1 f1 f.s1 i (by omega) i0 (by omega)) (sd f.e2 f2 f.s2 j (by omega) j0 (by omega)) (sd f.e3 f3 f.s3 k' (by omega) k0 (by omega)) le_rfl le_rfl le_rfl ix jy kz
  have kc : ((2147483648 - K : ℕ) : ℝ) = 2147483648 - K := by rw [Nat.cast_sub hK.le]; norm_num
  show ((2147483648 - K : ℕ) : ℝ) / 2 ^ 26 - _ ≤ _
  rw [kc]
  exact r

/-- **What a leaf with the test of the second order proves.** -/
theorem leafH_sound {φ : ℕ → ℝ → ℝ} {Kc far n' : ℕ} {L : List Nd} {R : List Row} {hats : List ℕ} {p : ℕ → ℝ} {s0 o1 o2 oc : ℕ} {q : Cq} (P : CqP φ Kc far n' L R hats p s0 o1 o2 oc q) {kk : Hk} (Q : HkP kk)
    (ee : ∀ i, i + 1 < L.length → dg B q.sc.E i = (iv L i).e)
    {h : Hd} (hE : ∀ p ∈ h.E, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (hN : ∀ p ∈ h.N, p.1 < 19 ∧ p.2 < 19 ∧ p.1 ≠ p.2) (lE : h.E.length = 51) (lF : h.F.length = 34)
    (hF : ∀ f ∈ h.F, f.e1 < 51 ∧ f.e2 < 51 ∧ f.e3 < 51) {lo hi : ℕ} {l : Lq} {Bs : List Bq} {D E F : Bq → ℕ → ℕ → ℕ} (hb : ∀ x ∈ List.zip l.mu Bs, BqP x.2 (D x.2) (E x.2) (F x.2))
    (t : leafH q kk (hqOf h) Bs lo hi l = true) :
    ∃ (σ : ℕ → ℕ → ℕ → ℕ) (tr : ℕ → ℕ → ℝ) (tu : ℕ → ℕ), Cert φ Kc n' L hats p s0 o1 o2 oc q h lo hi l Bs D E F σ tr tu (fun k => ln l.Ks k) ∧
      ∀ e < 51, ∀ g : ℕ → ℕ, tv l.kn l.tr 0 e = pk B 50 g → (∀ j < 50, g j < 268435456) → ∀ j < 50, tr e j = (2 * g j - 65535 * s0) / 2 ^ 27 := by
  rw [leafH_G] at t
  obtain ⟨σ, tr, a1, a2, X, sl, G, f, t, fin⟩ := leafGH_sound P Q ee hE hN lE hb t
  obtain ⟨H4, lay⟩ := P.lay
  rw [frc_eq] at t
  obtain ⟨hs, t, HS⟩ := hsOf_sound lay Q G.V1 G.V2 G.V3 t
  obtain ⟨t, fa⟩ := facsH_sound t
  simp only [zero_add] at t fa
  choose! tu ua htu using fa
  refine ⟨σ, tr, tu, ⟨G.sv, G.out, fun k hk => ⟨G.Kl k (by omega), ?_⟩, ?_⟩, G.tr0⟩
  · have mF : h.F.getD k fd0 ∈ h.F := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    obtain ⟨f1, f2, f3⟩ := turn_lt (hF _ mF) (tu k)
    rw [turn_k]
    obtain ⟨r, r1, r2, r3⟩ := facH_sound lay Q.O5 HS (le_of_eq G.sl1) G.SL (G.Kl k (by omega)) (G.vX _ f1 _) (G.vX _ f2 _) (G.vX _ f3 _) (G.dX _ f1 _) (G.dX _ f2 _) (G.dX _ f3 _) (G.h60 _ f2) (G.h60 _ f3) (htu k hk)
    exact G.face P lE f1 f2 f3 (fun _ _ => ⟨le_rfl, le_rfl⟩) G.h60 (G.Kl k (by omega)) r1 r2 r3
  · have := fin _ t
    rw [lF] at this
    exact this
end CAP.Face
