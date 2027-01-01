module

public import CAP.Face.FastKernel

/-! # The fast test of a leaf with the conditions of the second order

As `leafF` (`FastKernel.lean`), but the nodes pay only the credit of the angles and a quarter of the net loss of the interpolation; the means of 2, 4 and 8 neighbouring nodes pay the net loss of the
intervals (`Half.lean`).

A slab whose values are far above the bound needs one test of the plain kind. In a slab close to the bound the means are formed for a few rows only, the window of the face. The certificate names the rows and the
runs of slabs that are close to the bound.
`r` is the excess of a node over the bound, divided by 8 and rounded down, so that sums of 8 nodes stay below `2^31`. -/

@[expose] public section
namespace CAP.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- Constants. Lanes of 32 bits: `M29`: `2^29 - 1`, `M17`: `2^17 - 1` in 50 lanes, `O1`: ones in 49 lanes; `O5`: ones in 50 lanes; `H1`: `2^31`, `Mx`: `2^31 - 8` in the lanes of a slab. -/
structure Hk where
  (M29 M17 O1 O5 H1 Mx : Nat)
/-- The losses, unit `2^-40`: `l'` on the intervals, at least the credit `m e`; at the ends of an interval `l` is at least `m e + (l' - m e) / 4`. -/
noncomputable def losH (c : Sc) (k : Hk) (m l l' : Nat) : Bool :=
  and (and (noB l c.H) (and (noB l' c.H) (and (Nat.beq (l >>' 1600) 0) (Nat.beq (l' >>' 1568) 0))))
    (and (allB ((l' +' c.H) -' m *' c.E) c.H) (frc (m *' c.E +' (Nat.land ((l' -' m *' c.E) >>' 2) k.M29 +' k.O1)) fun q =>
      and (allB ((l +' c.H) -' q) c.H) (allB ((l +' c.H) -' Nat.shiftLeft q 32) c.H)))
/-- the net losses of the intervals with the unit `2^-26`, rounded up -/
def lamH (c : Sc) (k : Hk) (m l' : Nat) : Nat := Nat.land ((l' -' m *' c.E) >>' 14) k.M17 +' k.O1

/-- What the faces of a certificate share: ones, `2^31 - 8`, `2^31`; `2^31` minus: the loss of the third side, of the second side, of both; `G`: 8 more than the losses at both sides of a node of the second and of the
third side; the losses of the intervals, and for every node the losses at both sides of it. -/
structure Hs where
  (O Mx H1 HC HB HQ G LV V : Nat)
noncomputable def hsOf (L : Lay) (k : Hk) (LV : Nat) (f : Hs → Bool) : Bool :=
  frc (k.H1 -' LV *' L.C1) fun HC => frc (k.H1 -' Nat.land (LV *' L.P63) L.Md *' L.R1) fun HB => frc (k.H1 -' matK L LV LV 0) fun HQ =>
    frc (LV +' Nat.shiftLeft LV 32) fun V => frc (matK L V V 8) fun G => f ⟨L.O, k.Mx, k.H1, HC, HB, HQ, G, LV, V⟩

/-- The window of a face. `Mo`: mask of the nodes in the rows outside of the named ones, `s`: first bit of the window, `P`: `2` to the number of its bits; the other numbers are restricted to the window:
masks of the nodes, of the pairs in a row, of the pairs of rows, of the quadruples, and the numbers of `Hs`. -/
structure Wf where
  (Mo s P Mw Mc Mb Mq O Mx H1 G HC HB HQ : Nat)
/-- the means between two slabs that are close to the bound; `a`: the loss of the interval between them -/
def crsW (w : Wf) (E0 C0 B0 Q0 E C B Q a : Nat) : Bool :=
  and (allB (4 *' (E0 +' E) +' (w.H1 -' a *' w.O)) w.Mw) (and (allB (2 *' (C0 +' C) +' (w.HC -' a *' w.O)) w.Mc)
    (and (allB (2 *' (B0 +' B) +' (w.HB -' a *' w.O)) w.Mb) (allB ((Q0 +' Q) +' (w.HQ -' a *' w.O)) w.Mq)))
/-- the number of a slab -/
def slK (O C d1 d2 d3 X : Nat) (s : Sm) : Nat := s.b +' (d1 *' s.v1 +' (d2 *' s.v2 +' (d3 *' s.v3 +' (C +' b32 X s.c *' O))))
/-- `n` slabs far above the bound; the rest of the list goes to `f` -/
noncomputable def farF (M O C d1 d2 d3 X : Nat) (f : List Sm → Bool) (n : Nat) : List Sm → Bool :=
  Nat.rec (motive := fun _ => List Sm → Bool) (fun l => f l)
    (fun _ ih l => List.rec (motive := fun _ => Bool) false (fun s l' _ => and (allB (slK O C d1 d2 d3 X s) M) (ih l')) l) n
/-- The tests of a slab close to the bound: `T` is its number, `N` its window with the losses added again, `E` the excess, `Ec`, `Eb`, `Eq` the sums over neighbours. The numbers are not forced: they occur several times,
and the kernel keeps their values. -/
def cloT (w : Wf) (T N E Ec Eb Eq : Nat) : Bool :=
  and (allB T w.Mo) (and (allB N w.Mw) (and (allB (4 *' Ec +' w.HC) w.Mc) (and (allB (4 *' Eb +' w.HB) w.Mb) (allB (2 *' Eq +' w.HQ) w.Mq))))
/-- `n` slabs close to the bound. `sm`: there is a slab before in this run, with the excess `E0` and the sums `C0`, `B0`, `Q0`; `la`: the loss of the interval after it. -/
noncomputable def cloF (O C d1 d2 d3 X V LV : Nat) (w : Wf) (f : List Sm → Bool) (n : Nat) : List Sm → Bool → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Sm → Bool → Nat → Nat → Nat → Nat → Nat → Bool) (fun l _ _ _ _ _ _ => f l)
    (fun _ ih l sm E0 C0 B0 Q0 la => List.rec (motive := fun _ => Bool) false (fun s l' _ =>
      (fun T => (fun N => (fun E => (fun Ec Eb => (fun Eq =>
        and (cloT w T N E Ec Eb Eq) (and (cond sm (crsW w E0 C0 B0 Q0 E Ec Eb Eq la) true) (ih l' true E Ec Eb Eq (b32 LV s.c))))
        (Ec +' Ec >>' 1664)) (E +' E >>' 32) (E +' E >>' 1664)) (Nat.land N w.Mx >>' 3)) (Nat.mod (T >>' w.s) w.P +' (w.G +' (2 *' b32 V s.c) *' w.O))) (slK O C d1 d2 d3 X s)) l) n
/-- `m` pairs of runs, a run of far slabs and a run of slabs close to the bound, `k` slabs in all; `R`: their lengths, 6 bits each. `p`: least length of the first run. -/
noncomputable def runF (far clo : (List Sm → Bool) → Nat → List Sm → Bool) (m : Nat) : Nat → Nat → Nat → List Sm → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Sm → Bool) (fun k _ _ _ => Nat.beq k 0)
    (fun _ ih k R p l => frc (Nat.mod R 64) fun n1 => frc (Nat.mod (R >>' 6) 64) fun n2 => and (and (Nat.ble p n1) (Nat.ble (n1 +' n2) k))
      (frc (k -' (n1 +' n2)) fun k' => frc (R >>' 12) fun R' => far (clo (ih k' R' 1) n2) n1 l)) m

/-- the numbers of the window with the rows `w0 ≤ b < w1` -/
noncomputable def winF (L : Lay) (h : Hs) (b0 b1 c0 c1 u0 u1 w0 w1 M : Nat) (f : Wf → Bool) : Bool :=
  frc (1664 *' w0) fun s => frc (Nat.pow 2 (1664 *' (w1 -' w0))) fun P => frc (Nat.pow 2 (1664 *' (w1 -' w0 -' 1))) fun P1 =>
  frc (M -' maskK L u0 u1 c0 c1) fun Mo => frc (Nat.mod (maskK L b0 b1 c0 (c1 -' 1) >>' s) P) fun Mc => frc (Nat.mod (M >>' s) P) fun Mw => frc (Nat.mod Mw P1) fun Mb => frc (Nat.mod Mc P1) fun Mq =>
  frc (Nat.mod h.O P) fun O => frc (Nat.mod h.Mx P) fun Mx => frc (Nat.mod h.H1 P) fun H1 => frc (Nat.mod (h.G >>' s) P) fun G =>
  frc (Nat.mod (h.HC >>' s) P) fun HC => frc (Nat.mod (h.HB >>' s) P) fun HB => frc (Nat.mod (h.HQ >>' s) P) fun HQ => f ⟨Mo, s, P, Mw, Mc, Mb, Mq, O, Mx, H1, G, HC, HB, HQ⟩
/-- A face with its first side fixed. `wn`: numbers of the face, `u0`, `u1` (8 bits each): all nodes of the rows `b < u0` and `u1 ≤ b` are far above the bound; the window has one more row at each side;
the number of the pairs of runs (8 bits) and their lengths. -/
noncomputable def facH (L : Lay) (k5 : Nat) (h : Hs) (l : List Sm) (d XX lo hi : Nat) (q : Fq) (K wn : Nat) : Bool :=
  frc (b32 d q.d1) fun d1 => frc (b32 d q.d2) fun d2 => frc (b32 d q.d3) fun d3 => and (and (Nat.ble (d1 +' (d2 +' d3)) 1024) (Nat.ble 2097152 K))
    (frc (b8 lo q.r1) fun a0 => frc (b8 hi q.r1 -' a0) fun k => frc (b8 lo q.r2) fun b0 => frc (b8 hi q.r2) fun b1 => frc (b8 lo q.r3) fun c0 => frc (b8 hi q.r3) fun c1 => frc (b8 wn 0) fun u0 => frc (b8 wn 8) fun u1 =>
      and (and (and (Nat.blt b0 b1) (Nat.blt c0 c1)) (and (Nat.ble b0 u0) (and (Nat.ble u0 u1) (Nat.ble u1 b1))))
      (frc (matK L (v32 XX q.x2) (v32 XX q.x3) (K -' 1048576) -' h.G) fun C => frc ((v32 XX q.x1 +' 1048576 *' k5) -' 2 *' h.V) fun X => frc (maskK L b0 b1 c0 c1) fun M =>
        winF L h b0 b1 c0 c1 u0 u1 (cond (Nat.blt b0 u0) (u0 -' 1) b0) (cond (Nat.blt u1 b1) (u1 +' 1) b1) M fun w =>
          drpF (fun l => runF (farF M h.O C d1 d2 d3 X) (fun f n l => cloF h.O C d1 d2 d3 X h.V h.LV w f n l false 0 0 0 0 0) (b8 wn 16) k (wn >>' 24) 0 l) a0 l))
/-- all faces; the bits of `tu` above the turns: 72 bits for every face -/
noncomputable def facsH (L : Lay) (k5 : Nat) (h : Hs) (l : List Sm) (d XX lo hi tu Ks : Nat) (f : Nat → Bool) (F : List Fz) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun s => f s)
    (fun q _ ih s => and (trnF q (fun q' => facH L k5 h l d XX lo hi q' (b32 Ks q.k) (Nat.mod (tu >>' (68 +' 36 *' q.t)) 4722366482869645213696)) (Nat.mod (tu >>' q.t) 4)) (ih (s +' b32 Ks q.k))) F

/-! ### Edges
An edge is tested on the intervals of its own range. Outside of it the function of its side can have a large second derivative, and no configuration of the box has its inner product there. -/
/-- a number that makes the lanes of the intervals outside of `a ≤ i < b` pass every test; `O5`: ones in 50 lanes of 32 bits -/
def outK (c : Sc) (O5 a b : Nat) : Nat :=
  Nat.shiftLeft (4755801206503243776 *' spd c (O5 -' (Nat.mod O5 (Nat.pow 2 (32 *' b)) -' Nat.mod O5 (Nat.pow 2 (32 *' a))))) 3200
/-- As `edgF`; `lo`, `hi`: the ranges, 8 bits for every edge. -/
noncomputable def edgH (g : Eg) (c : Sc) (O5 sh : Nat) (S : S6) (T : Nat) (f : Nat → Bool) (cs : List (Nat × Nat × Nat)) : List Kn → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Kn → Nat → Nat → Nat → Bool) (fun _ _ _ X => f X)
    (fun p _ ih ks lo hi X => List.rec (motive := fun _ => Bool) false (fun k ks' _ =>
      frc (pairE S g.t (sh +' outK c O5 (b8 lo 0) (b8 hi 0 -' 1)) g.K p.1) fun E => and (allB E g.H)
        (frc (mrF g.lo (Nat.mod E g.lo.P2)) fun V => frc (Nat.mod (T >>' p.2.2) (Nat.pow 2 256)) fun τ => frc (knV k τ) fun t => frc (lo >>' 8) fun lo' => frc (hi >>' 8) fun hi' =>
          and (Nat.ble t (V +' g.F)) (ih ks' lo' hi' (X +' Nat.shiftLeft (twoV g V t) p.2.1)))) ks) cs

noncomputable def headH (c : Cq) (k : Hk) (hi : Nat) (l : Lq) : Bool :=
  and (Nat.ble l.m 1024) (and (Nat.ble (l.n0 +' (l.n1 +' (l.n2 +' (l.n3 +' (l.n4 +' l.n5))))) 1024) (and (and (noB hi c.h7) (noB (hi +' c.t67) c.h7)) (and (noB l.Ks c.hK) (losH c.sc k l.m l.l l.l'))))
/-- **The test of a leaf with the conditions of the second order.** -/
noncomputable def leafH (c : Cq) (k : Hk) (h : Hq) (Bs : List Bq) (lo hi : Nat) (l : Lq) : Bool :=
  and (headH c k hi l) (balS (fun a1 b1 a2 k0 => matsF c l a1 b1 a2 fun S => outsF c.og S l.ks (fun sN =>
    frc (shF c.sc l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 l.l l.l') fun sh => edgH c.eg c.sc k.O5 sh S l.tr (fun X => frc X fun X => and (noB X c.hX)
      (basF c.H30 l.m l.n0 l.n1 l.n2 l.n3 l.n4 l.n5 (fun sl => frc (lamH c.sc k l.m l.l') fun LV => hsOf c.LL k LV fun hs => facsH c.LL k.O5 hs sl l.d X lo hi l.tu l.Ks (fun sK =>
        Nat.ble ((((c.U2 +' k0) +' sK *' 16777216) +' diagS S.h *' 16777216) +' c.P2 *' (19 *' l.m +' sum19 l.d)) (sN *' 524288 +' c.os)) h.F 0) c.tq)) h.E l.kn lo hi 0) h.N 0)
    (List.zip l.mu Bs) 0 0 0 0 0)
end CAP.Face.K
