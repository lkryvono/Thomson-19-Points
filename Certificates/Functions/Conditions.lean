import Certificates.Functions.Division

/-! # Further conditions of a divided triangulation

The bound of the balance is a parameter here: the tubes of the charts are wider if the bound is smaller. A ball of the local part (`Certificates/Balls/Dones.lean`) can be used as a condition, too. -/
noncomputable section
namespace N19.Near
open CAP.Face CaseGeometry N19.Hull N19.Lab CAP.Quartic
open CAP.Face.K (Bq Hd)

/-- the main property with the bound `RB` of the balance -/
def MnB (RB : ℕ) (X : Config) : Config → Prop := fun Y => Min X Y → Bal T0 RB Y → Good X Y
/-- **A tube is a condition.** -/
theorem tube_condB {RB A k0 : ℕ} (sm : smK A = true) {p q : List ℕ} {b : Bq} (h : linK A k0 p q b = true) {X : Config}
    (tu : ∀ Y, Min X Y → InB T0 RB Y → tf A Y < -((k0 : ℕ) : ℝ) / 2 ^ 24 → Good X Y) (h' : Hd) (os : List (Bq × Bq)) : CondP b (dB b) (eB b) (fB b) (Nout h' os (MnB RB X)) :=
  lin_cond sm h fun Y σ π _ l => .inl fun m c => by
    obtain ⟨ρ, c⟩ := c
    exact (tu _ (m.perm π) (c.id id0 π) l).of_perm
/-- **A ball that is treated is a condition.** -/
theorem ball_condB {RB T R : ℕ} {X : Config} (t : tabK T = true) {p q : List ℕ} {b : Bq} (h : imgK T R p q b = true) (d : Done X T R) (h' : Hd) (os : List (Bq × Bq)) :
    CondP b (dB b) (eB b) (fB b) (Nout h' os (MnB RB X)) :=
  (img_sound t h).1.cond fun Y σ l => .inl fun m _ => by
    obtain ⟨π, i⟩ := (img_sound t h).2 Y σ m.unit l
    exact (d _ (m.perm π) i).of_perm
/-- the balance and the main part give the theorem of the triangulation -/
theorem treat_balB {RB : ℕ} {h : Hd} {X : Config} (b : Treat (fun Y => Bal T0 RB Y) h) (t : Treat (MnB RB X) h) : Treat (fun Y => Min X Y → Good X Y) h :=
  fun Y hY A σ hσ m => t Y hY A σ hσ m (b Y hY A σ hσ)
end N19.Near
