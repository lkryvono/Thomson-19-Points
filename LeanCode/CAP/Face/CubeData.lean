module

public import CAP.Face.TabSound

/-! # All facts about the tables of the cube from the tests of the kernel -/

@[expose] public noncomputable section
namespace CAP.Face
open Real K

local notation "B" => (4294967296 : ℕ)
attribute [local irreducible] pk

/-- The tables of the cube, one entry for every slab. `V2`, `V3`, `Q2`, `Q3`: angles and quotients of the second and of the third side in the order of
the first; `D`, `R`, `C`: witnesses; `Of`: switch; `M`: sums of the quotients with the hats. -/
structure Cb where
  (X E S T : ℕ) (L : List Nd) (D V V2 V3 A Q Q2 Q3 R C Of : List ℕ) (M : List (List ℕ)) (hats : List ℕ)
def Cb.tb (c : Cb) (a : ℕ) : Tb := ⟨sl c.A a, sl c.Of a, c.M.getD a [], sl c.V a, sl c.V2 a, sl c.V3 a⟩

/-- the tests of one slab that need no other slab -/
structure SlabOK (Kc far m18 m19 m20 m29 : ℕ) (c : Cb) (a : ℕ) : Prop where
  node : nodesT c.X c.E c.S c.T c.D c.V c.A a = true
  quo : quosT 50 c.X c.E c.S c.T c.Q c.R a = true
  mat : slabM 50 c.S c.T c.hats (sl c.Q a) (sl c.Q2 a) (sl c.Q3 a) (sl c.Of a) (c.M.getD a []) a = true
  cr : credT 50 c.S c.T c.L (sl c.C a) a = true
  vs : trT 50 (sl c.V a) (sl c.V a) = true
  as : trT 50 (sl c.A a) (sl c.A a) = true
  qs : trT 50 (sl c.Q a) (sl c.Q a) = true
  v3 : trT 50 (sl c.V3 a) (sl c.V2 a) = true
  q3 : trT 50 (sl c.Q3 a) (sl c.Q2 a) = true
  low : (lowT m19 (sl c.A a) && (lowT m29 (sl c.Of a) && (lowT m18 (sl c.V a) && (lowT m18 (sl c.V2 a) && (lowT m18 (sl c.V3 a) &&
    ((c.M.getD a []).all (lowT m20) && Nat.beq (c.M.getD a []).length c.hats.length)))))) = true
  far1 : ln c.X a + far ≤ 16384

theorem eqT_of {n : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (h : ∀ a b c, a < n → b < n → c < n → f a b c = g a b c) : eqT n f g = true :=
  allN_iff.mpr fun a ha => allN_iff.mpr fun b hb => allN_iff.mpr fun c hc => by rw [h a b c ha hb hc]; exact Nat.beq_refl _

theorem cube_of {Kc far m18 m19 m20 m29 : ℕ} {c : Cb} {tb : List Tb} (h18 : m18 = pk B NL fun _ => 2 ^ 32 - 2 ^ 18) (h19 : m19 = pk B NL fun _ => 2 ^ 32 - 2 ^ 19)
    (h20 : m20 = pk B NL fun _ => 2 ^ 32 - 2 ^ 20) (h29 : m29 = pk B NL fun _ => 2 ^ 32 - 2 ^ 29) (ax : axT Kc 50 c.X c.E c.S c.T c.L = true)
    (ok : ∀ a < 50, SlabOK Kc far m18 m19 m20 m29 c a) (as : swapT 50 c.A c.A = true) (v2 : swapT 50 c.V2 c.V = true) (q2 : swapT 50 c.Q2 c.Q = true)
    (far0 : 0 < far) (len : tb.length = 50) (get : ∀ a < 50, tb.getD a tb0 = c.tb a) :
    CubeP Kc 50 c.X c.E c.S c.T far c.L tb c.D c.V c.A c.Q c.R c.hats := by
  have P := axT_sound ax
  have tr : ∀ {F G : ℕ → ℕ} (h : ∀ a < 50, trT 50 (F a) (G a) = true) {a b c : ℕ}, a < 50 → b < 50 → c < 50 → ln (F a) (52 * b + c) = ln (G a) (52 * c + b) :=
    fun h a b c ha hb hc => trT_sound (h a ha) (by norm_num) hb hc
  have V2 : ∀ a b d, a < 50 → b < 50 → d < 50 → ln (sl c.V2 a) (52 * b + d) = en c.V b a d := fun a b d ha hb hd => swapT_sound v2 ha hb (by omega)
  have Q2 : ∀ a b d, a < 50 → b < 50 → d < 50 → ln (sl c.Q2 a) (52 * b + d) = en c.Q b a d := fun a b d ha hb hd => swapT_sound q2 ha hb (by omega)
  have V3 : ∀ a b d, a < 50 → b < 50 → d < 50 → ln (sl c.V3 a) (52 * b + d) = en c.V d a b := fun a b d ha hb hd => by
    rw [tr (fun a ha => (ok a ha).v3) ha hb hd, V2 a d b ha hd hb]
  have Q3 : ∀ a b d, a < 50 → b < 50 → d < 50 → ln (sl c.Q3 a) (52 * b + d) = en c.Q d a b := fun a b d ha hb hd => by
    rw [tr (fun a ha => (ok a ha).q3) ha hb hd, Q2 a d b ha hd hb]
  refine ⟨P, ⟨fun a ha => (ok a ha).node, ?_, ?_, ?_⟩, ⟨fun a ha => (ok a ha).quo, ?_⟩, fun i j k hi hj hk l => ?_, far0, fun a ha => (ok a ha).far1, le_rfl, len,
    fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eqT_of fun a b d ha hb hd => tr (fun a ha => (ok a ha).vs) ha hb hd
  · exact eqT_of fun a b d ha hb hd => swapT_sound as ha hb (by omega)
  · exact eqT_of fun a b d ha hb hd => tr (fun a ha => (ok a ha).as) ha hb hd
  · exact eqT_of fun a b d ha hb hd => tr (fun a ha => (ok a ha).qs) ha hb hd
  · exact credT_sound (ok i (by omega)).cr hj hk l
  · -- sizes
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ht
    have ha' : a < 50 := by omega
    have g : tb[a] = c.tb a := by rw [← get a ha', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
    rw [g]
    have l := (ok a ha').low
    simp only [Bool.and_eq_true, List.all_eq_true] at l
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := l
    have s1 := lowT_sound (by norm_num) h19 l1
    have s2 := lowT_sound (by norm_num) h29 l2
    have s3 := lowT_sound (by norm_num) h18 l3
    have s4 := lowT_sound (by norm_num) h18 l4
    have s5 := lowT_sound (by norm_num) h18 l5
    have s6 : ∀ q ∈ c.M.getD a [], _ := fun q hq => lowT_sound (by norm_num) h20 (l6 q hq)
    norm_num at s1 s2 s3 s4 s5 s6
    exact ⟨s1.1, s2.1, fun q hq => (s6 q hq).1, Nat.eq_of_beq_eq_true l7, s3.1, s4.1, s5.1, s1.2, fun t ht => (s2.2 t ht).le, fun t ht q hq => (s6 q hq).2 t ht,
      s3.2, s4.2, s5.2⟩
  · intro a b d ha hb hd; rw [get a ha, ← ln_dg]; rfl
  · intro a b d ha hb hd; rw [get a ha, ← ln_dg]; rfl
  · intro a b d ha hb hd; rw [get a ha, ← ln_dg]; exact V2 a b d ha hb hd
  · intro a b d ha hb hd; rw [get a ha, ← ln_dg]; exact V3 a b d ha hb hd
  · intro a b d ha hb hd u; rw [get a ha, ← ln_dg]; exact (slabM_sound (ok a ha).mat hb hd u).1
  · intro a b d ha hb hd u
    rw [get a ha]
    have := (slabM_sound (ok a ha).mat hb hd u).2
    rwa [Q2 a b d ha hb hd, Q3 a b d ha hb hd] at this
end CAP.Face
