import N19.Local.Near

/-! # Minimizers after an orthogonal map -/
noncomputable section
namespace N19.Near
open CaseGeometry N19.Hull
variable {X Y : Config}
/-- a minimizer after an orthogonal map -/
theorem Min.map (m : Min X Y) (Q : V ≃ₗᵢ[ℝ] V) : Min X fun i => Q (Y i) where
  unit i := (Q.norm_map _).trans (m.unit i)
  stat := CAP.Slab.stat_map Q m.stat
  sep i j h := by rw [← map_sub, Q.norm_map]; exact m.sep i j h
  le := by rw [CAP.Slab.en_map Q]; exact m.le
/-- a part of a ball in which the energy is larger -/
theorem Min.no (m : Min X Y) {e : ℝ} (hX : CAP.Slab.en X ≤ e) (h : e < CAP.Slab.en Y) : Good X Y := absurd (m.le.trans hX) (not_le.mpr h)
end N19.Near
