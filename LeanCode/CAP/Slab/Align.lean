module

public import CAP.Slab.Real
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Alignment of two configurations by an orthogonal map

* `exists_align`: an orthogonal map for which the matrix of the products of the coordinates is symmetric and positive semidefinite,
* `procrustes`: the distance of the inner products bounds the distance of the aligned points,
* `align`: the statement for the displacement from a centre, whose points need not be unit vectors,
* `align_near`: an alignment that does not increase the distance.
-/

@[expose] public section

noncomputable section
namespace CAP.Slab.Align
open Finset Matrix
variable {n : ℕ}

/-- The value of the alignment: `∑_a <P_a, U Y_a>`. -/
def alignF (Y P : Fin n → Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ a, ∑ k, P a k * U.mulVec (Y a) k

/-- The matrix `∑_a (U Y_a) P_aᵀ`. -/
def alignS (Y P : Fin n → Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) : ℝ :=
  ∑ a, U.mulVec (Y a) k * P a l

theorem alignF_mul (Y P : Fin n → Fin 3 → ℝ) (G U : Matrix (Fin 3) (Fin 3) ℝ) :
    alignF Y P (G * U) = ∑ k, ∑ m, G k m * alignS Y P U m k := by
  unfold alignF alignS
  have e1 : ∀ a k, (G * U).mulVec (Y a) k = ∑ m, G k m * U.mulVec (Y a) m := by
    intro a k
    rw [← Matrix.mulVec_mulVec]
    rfl
  simp only [e1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a _ => ?_
  ring

theorem alignF_eq_trace (Y P : Fin n → Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    alignF Y P U = ∑ k, alignS Y P U k k := by
  have h := alignF_mul Y P 1 U
  rw [Matrix.one_mul] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro b _ hb
    rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (mem_univ k) h

/-! ## The orthogonal group is compact -/

theorem isCompact_orth : IsCompact {U : Matrix (Fin 3) (Fin 3) ℝ | U ∈ Matrix.orthogonalGroup (Fin 3) ℝ} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1
      : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : IsClosed {U : Matrix (Fin 3) (Fin 3) ℝ | U ∈ Matrix.orthogonalGroup (Fin 3) ℝ} := by
    have e : {U : Matrix (Fin 3) (Fin 3) ℝ | U ∈ Matrix.orthogonalGroup (Fin 3) ℝ}
        = {U : Matrix (Fin 3) (Fin 3) ℝ | U * Uᵀ = 1} := by
      ext U
      exact Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ
    rw [e]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  refine IsCompact.of_isClosed_subset hbox hcl ?_
  intro U hU
  have h1 : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hU
  refine Set.mem_univ_pi.mpr fun k => Set.mem_univ_pi.mpr fun m => ?_
  rw [Set.mem_Icc]
  have h2 : (U * Uᵀ) k k = 1 := by rw [h1, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.transpose_apply] at h2
  have h3 : U k m ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← h2]
    have := single_le_sum (f := fun m => U k m * U k m) (fun m _ => mul_self_nonneg (U k m)) (mem_univ m)
    simpa [sq] using this
  exact abs_le.mp (abs_le_of_sq_le_sq h3 zero_le_one)

/-! ## Rotations and reflections -/

theorem plane_zero {A B : ℝ} (h : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → c * A + s * B ≤ A) : B = 0 := by
  by_contra hB
  have hpos : 0 < A ^ 2 + B ^ 2 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (A ^ 2 + B ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.sqrt_pos.mpr hpos
  have hρ2 : ρ ^ 2 = A ^ 2 + B ^ 2 := by rw [hρ]; exact Real.sq_sqrt hpos.le
  have h1 := h (A / ρ) (B / ρ) (by field_simp; linarith)
  have e : A / ρ * A + B / ρ * B = ρ := by
    field_simp
    linarith
  rw [e] at h1
  have hB2 : 0 < B ^ 2 := by positivity
  nlinarith

/-- The rotation of the coordinate plane `(0, 1)`. -/
def rot01 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]

/-- The rotation of the coordinate plane `(0, 2)`. -/
def rot02 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, 0, -s; 0, 1, 0; s, 0, c]

/-- The rotation of the coordinate plane `(1, 2)`. -/
def rot12 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, c, -s; 0, s, c]

theorem rot01_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : rot01 c s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot01, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h | ring

theorem rot02_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : rot02 c s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot02, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h | ring

theorem rot12_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : rot12 c s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot12, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h | ring

/-- The reflection `1 - 2 u uᵀ`. -/
def refl (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k m => (if k = m then 1 else 0) - 2 * u k * u m

theorem sum3 (f : Fin 3 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem refl_mem {u : Fin 3 → ℝ} (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    refl u ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have key : ∀ i j : Fin 3, (refl u * (refl u)ᵀ) i j
      = (if i = j then 1 else 0) + 4 * u i * u j * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by
    intro i j
    rw [Matrix.mul_apply, sum3]
    simp only [refl, Matrix.of_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  ext i j
  rw [key, h, sub_self, mul_zero, add_zero, Matrix.one_apply]

/-- **Alignment.** There is an orthogonal map `U` for which `S = ∑_a (U Y_a) P_aᵀ` is symmetric and positive
semidefinite. -/
theorem exists_align (Y P : Fin n → Fin 3 → ℝ) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
      (∀ k l : Fin 3, alignS Y P U k l = alignS Y P U l k) ∧
      (∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * alignS Y P U k l) ∧ alignF Y P 1 ≤ alignF Y P U := by
  have hcont : ContinuousOn (alignF Y P) {U : Matrix (Fin 3) (Fin 3) ℝ | U ∈ Matrix.orthogonalGroup (Fin 3) ℝ} := by
    refine Continuous.continuousOn ?_
    unfold alignF
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    exact (continuous_apply k).comp (continuous_id.matrix_mulVec continuous_const)
  obtain ⟨U, hU, hmax⟩ := isCompact_orth.exists_isMaxOn ⟨1, Submonoid.one_mem (Matrix.orthogonalGroup (Fin 3) ℝ)⟩ hcont
  have hmax' := isMaxOn_iff.mp hmax
  set S := alignS Y P U with hS
  have hle : ∀ G : Matrix (Fin 3) (Fin 3) ℝ, G ∈ Matrix.orthogonalGroup (Fin 3) ℝ →
      ∑ k, ∑ m, G k m * S m k ≤ ∑ k, S k k := by
    intro G hG
    have h := hmax' (G * U) (Submonoid.mul_mem _ hG hU)
    rw [alignF_mul, alignF_eq_trace] at h
    exact h
  refine ⟨U, hU, ?_, ?_, hmax' 1 (Submonoid.one_mem (Matrix.orthogonalGroup (Fin 3) ℝ))⟩
  · -- symmetry, from the three rotations
    have h01 : S 0 1 = S 1 0 := by
      have := plane_zero (A := S 0 0 + S 1 1) (B := S 0 1 - S 1 0) fun c s hcs => by
        have h := hle (rot01 c s) (rot01_mem hcs)
        simp [rot01, sum3] at h
        linarith
      linarith
    have h02 : S 0 2 = S 2 0 := by
      have := plane_zero (A := S 0 0 + S 2 2) (B := S 0 2 - S 2 0) fun c s hcs => by
        have h := hle (rot02 c s) (rot02_mem hcs)
        simp [rot02, sum3] at h
        linarith
      linarith
    have h12 : S 1 2 = S 2 1 := by
      have := plane_zero (A := S 1 1 + S 2 2) (B := S 1 2 - S 2 1) fun c s hcs => by
        have h := hle (rot12 c s) (rot12_mem hcs)
        simp [rot12, sum3] at h
        linarith
      linarith
    intro k l
    show S k l = S l k
    fin_cases k <;> fin_cases l
    · rfl
    · exact h01
    · exact h02
    · exact h01.symm
    · rfl
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · rfl
  · -- positivity, from the reflections
    have hunit : ∀ u : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 → 0 ≤ ∑ k, ∑ l, u k * u l * S k l := by
      intro u hu
      have h := hle (refl u) (refl_mem hu)
      have e : ∑ k, ∑ m, refl u k m * S m k = ∑ k, S k k - 2 * ∑ k, ∑ l, u k * u l * S l k := by
        simp only [refl, Matrix.of_apply, sum3]
        simp
        ring
      rw [e] at h
      have e2 : ∑ k, ∑ l, u k * u l * S l k = ∑ k, ∑ l, u k * u l * S k l := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      linarith
    intro u
    by_cases hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0
    · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      simp [sum3, hu0, hu1, hu2]
    · have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hu)
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := ⟨_, rfl⟩
      have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by rw [hr]; exact Real.sq_sqrt hpos.le
      have h1 := hunit (fun k => u k / r) (by field_simp; linarith)
      have e : ∑ k, ∑ l, u k / r * (u l / r) * S k l = 1 / r ^ 2 * ∑ k, ∑ l, u k * u l * S k l := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun l _ => ?_
        field_simp
      rw [e] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)



/-! ## Products -/

def dot (x y : Fin 3 → ℝ) := ∑ k, x k * y k

/-- The difference of two configurations. -/
def dsub (y p : Fin n → Fin 3 → ℝ) : Fin n → Fin 3 → ℝ := fun i k => y i k - p i k

/-- **A rearrangement of a sum of products of inner products.** -/
theorem bilin (A B C D : Fin n → Fin 3 → ℝ) :
    ∑ i, ∑ j, dot (A i) (B j) * dot (C i) (D j)
      = ∑ k, ∑ l, (∑ i, A i k * C i l) * (∑ j, B j k * D j l) := by
  have e1 : ∀ i j, dot (A i) (B j) * dot (C i) (D j)
      = ∑ k, ∑ l, A i k * C i l * (B j k * D j l) := by
    intro i j
    unfold dot
    rw [Finset.sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have e2 : ∀ k l, (∑ i, A i k * C i l) * (∑ j, B j k * D j l)
      = ∑ i, ∑ j, A i k * C i l * (B j k * D j l) := fun k l => Finset.sum_mul_sum _ _ _ _
  simp only [e1, e2]
  conv_lhs => enter [2, i]; rw [sum_comm]
  exact sum_comm.trans (sum_congr rfl fun k _ =>
    (sum_congr rfl fun i _ => sum_comm).trans sum_comm)

theorem dot_sub_expand (p y : Fin n → Fin 3 → ℝ) (i j : Fin n) :
    dot (y i) (y j) - dot (p i) (p j) = dot (p i) (dsub y p j) + dot (dsub y p i) (p j)
      + dot (dsub y p i) (dsub y p j) := by
  unfold dsub
  simp only [dot, Fin.sum_univ_three]
  ring



/-- **The bounds of the aligned distance**, in coordinates. -/
theorem procrustes (p y : Fin n → Fin 3 → ℝ) (hsym : ∀ k l, ∑ i, y i k * p i l = ∑ i, y i l * p i k)
    (hpsd : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, y i k * p i l) :
    (∑ i, ∑ k, (dsub y p i k) ^ 2) ^ 2 / 6 ≤
      ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2 ∧
    2 * (∑ i, ∑ j, dot (p i) (dsub y p j) ^ 2) -
      (∑ i, ∑ j, dot (dsub y p i) (dsub y p j) ^ 2)
      ≤ ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2 := by
  set d := dsub y p with hd
  set N : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * d i l with hN
  set T : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * p i l with hT
  set R : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, p i k * p i l with hR
  have hS : ∀ k l, ∑ i, y i k * p i l = T k l + R k l := by
    intro k l
    rw [hT, hR, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd]
    unfold dsub
    ring
  have hTs : ∀ k l, T l k = T k l := by
    intro k l
    have h1 := hsym k l
    rw [hS, hS] at h1
    have h2 : R k l = R l k := by
      rw [hR]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have s1 : ∑ i, ∑ j, dot (p i) (d j) * dot (p i) (d j) = ∑ k, ∑ l, R k l * N k l := bilin p d p d
  have s2 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (p j) = ∑ k, ∑ l, N k l * R k l := bilin d p d p
  have s3 : ∑ i, ∑ j, dot (d i) (d j) * dot (d i) (d j) = ∑ k, ∑ l, N k l * N k l := bilin d d d d
  have s4 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (p j) = ∑ k, ∑ l, T l k * T k l := by
    rw [bilin p d d p]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s5 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (d j) = ∑ k, ∑ l, T l k * N k l := by
    rw [bilin p d d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s6 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (d j) = ∑ k, ∑ l, N k l * T l k := by
    rw [bilin d p d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hL : ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
      = ∑ k, ∑ l, (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l) := by
    have e : ∀ i j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
        = dot (p i) (d j) * dot (p i) (d j) + dot (d i) (p j) * dot (d i) (p j) + dot (d i) (d j) * dot (d i) (d j)
          + 2 * (dot (p i) (d j) * dot (d i) (p j)) + 2 * (dot (p i) (d j) * dot (d i) (d j))
          + 2 * (dot (d i) (p j) * dot (d i) (d j)) := by
      intro i j
      rw [dot_sub_expand p y i j]
      ring
    simp only [e, sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2, s3, s4, s5, s6]
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    rw [hTs k l]
    ring
  have hNS : 0 ≤ ∑ k, ∑ l, N k l * (T k l + R k l) := by
    have e : ∑ k, ∑ l, N k l * (T k l + R k l) = ∑ i, ∑ k, ∑ l, d i k * d i l * ∑ j, y j k * p j l := by
      symm
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [hS, hN]
      simp only
      rw [Finset.sum_mul]
    rw [e]
    exact sum_nonneg fun i _ => hpsd (d i)
  have tr : ∑ i, ∑ k, d i k ^ 2 = N 0 0 + N 1 1 + N 2 2 := by
    simp only [Fin.sum_univ_three, hN, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hL, tr]
    have key : ∑ k, ∑ l, (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l)
        = ∑ k, ∑ l, (2 * (T k l + N k l / 2) ^ 2 + N k l ^ 2 / 2) + 2 * ∑ k, ∑ l, N k l * (T k l + R k l) := by
      simp only [Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rw [key]
    have low : ∑ k, ∑ l, (if k = l then N k l ^ 2 / 2 else 0) ≤ ∑ k, ∑ l, (2 * (T k l + N k l / 2) ^ 2 + N k l ^ 2 / 2) :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => by
        split
        · exact le_add_of_nonneg_left (by positivity)
        · positivity
    simp only [Finset.sum_ite_eq, mem_univ, if_true, Fin.sum_univ_three (f := fun k => N k k ^ 2 / 2)] at low
    nlinarith [sq_nonneg (N 0 0 - N 1 1), sq_nonneg (N 0 0 - N 2 2), sq_nonneg (N 1 1 - N 2 2)]
  · rw [hL, show (∑ i, ∑ j, dot (p i) (d j) ^ 2) = ∑ k, ∑ l, R k l * N k l from by simpa only [sq] using s1,
      show (∑ i, ∑ j, dot (d i) (d j) ^ 2) = ∑ k, ∑ l, N k l * N k l from by simpa only [sq] using s3]
    simp only [Finset.mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => by
      nlinarith only [sq_nonneg (T k l + N k l)]


/-! ## The statements for configurations -/
open scoped RealInnerProductSpace

theorem dot_inner (x y : V) : dot x.ofLp y.ofLp = ⟪x, y⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) : ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

/-- The isometry of an orthogonal matrix. -/
def orthEquiv {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
    simp only [toLpLin_apply, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)
theorem orthEquiv_apply {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x : V) (k : Fin 3) : (orthEquiv hU x) k = U.mulVec x.ofLp k := rfl

/-- **Alignment with a centre.** -/
theorem align {c : ℕ → ℕ → ℝ} {f G R2 : ℝ} (hf : ∀ v : ℕ → ℝ, f * ip v v ≤ ∑ i ∈ range n, ip (c i) v ^ 2) {Y : Fin n → V}
    (hG : ∑ i : Fin n, ∑ j : Fin n, (⟪Y i, Y j⟫ - ip (c i) (c j)) ^ 2 ≤ 2 * G) (h1 : 12 * G < (2 * f - R2) ^ 2) (h2 : R2 ≤ 2 * f) (h3 : 2 * G ≤ 2 * f * R2 - R2 ^ 2) :
    ∃ (Q : V ≃ₗᵢ[ℝ] V) (d : ℕ → ℕ → ℝ), Disp (fun i => Q (Y i)) c d ∧ ga n c d 0 1 = 0 ∧ ga n c d 1 2 = 0 ∧ ga n c d 2 0 = 0 ∧ dt n d d ≤ R2 := by
  let P : Fin n → Fin 3 → ℝ := fun i k => c i k
  obtain ⟨U, hU, hs, hp, -⟩ := exists_align (fun i => (Y i).ofLp) P
  let Q := orthEquiv hU
  let Z : Fin n → V := fun i => Q (Y i)
  obtain ⟨p1, p2⟩ := procrustes P (fun i => (Z i).ofLp) hs hp
  let d : ℕ → ℕ → ℝ := fun i a => if h : i < n ∧ a < 3 then Z ⟨i, h.1⟩ ⟨a, h.2⟩ - c i a else 0
  have de : ∀ (i : Fin n) (a : Fin 3), d i a = Z i a - c i a := fun i a => dif_pos (⟨i.isLt, a.isLt⟩ : (i : ℕ) < n ∧ (a : ℕ) < 3)
  have ds : ∀ i, dsub (fun i => (Z i).ofLp) P i = fun a : Fin 3 => d i a := fun i => by funext a; exact (de i a).symm
  have ipc : ∀ i j : Fin n, dot (P i) (P j) = ip (c i) (c j) := fun i j => by unfold dot ip; rw [Fin.sum_univ_three]; rfl
  have e1 : ∑ i, ∑ j, (dot (Z i).ofLp (Z j).ofLp - dot (P i) (P j)) ^ 2 ≤ 2 * G := by
    refine le_of_eq_of_le (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) hG
    rw [dot_inner, ipc, show ⟪Z i, Z j⟫ = ⟪Y i, Y j⟫ from Q.inner_map_map _ _]
  simp only [ds] at p1 p2
  have dd : ∑ i : Fin n, ∑ k : Fin 3, d i k ^ 2 = dt n d d := by
    unfold dt; rw [sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range]; exact sum_congr rfl fun k _ => sq _
  have ipd : ∀ (u v : ℕ → ℝ), dot (fun a : Fin 3 => u a) (fun a : Fin 3 => v a) = ip u v := fun u v => by unfold dot ip; rw [Fin.sum_univ_three]; rfl
  have f1 : f * dt n d d ≤ ∑ i : Fin n, ∑ j : Fin n, dot (P i) (fun a : Fin 3 => d j a) ^ 2 := by
    rw [sum_comm, dt_ip, mul_sum, sum_range]
    refine sum_le_sum fun j _ => (hf (d j)).trans (le_of_eq ?_)
    rw [sum_range]; exact sum_congr rfl fun i _ => by rw [← ipd]
  have f2 : ∑ i : Fin n, ∑ j : Fin n, dot (fun a : Fin 3 => d i a) (fun a : Fin 3 => d j a) ^ 2 ≤ dt n d d ^ 2 := by
    have cs : ∀ v w : ℕ → ℝ, ip v w ^ 2 ≤ ip v v * ip w w := fun v w => by
      unfold ip; nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), sq_nonneg (v 0 * w 2 - v 2 * w 0), sq_nonneg (v 1 * w 2 - v 2 * w 1)]
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ip (d i) (d i) * ip (d j) (d j) := sum_le_sum fun i _ => sum_le_sum fun j _ => by rw [ipd]; exact cs _ _
      _ = _ := by rw [dt_ip, sq, sum_mul_sum, sum_range]; exact sum_congr rfl fun i _ => (sum_range (fun j => ip (d i) (d i) * ip (d j) (d j))).symm
  rw [dd] at p1
  have x0 := dt_nonneg n d
  have x1 : dt n d d ^ 2 ≤ 12 * G := by linarith [p1.trans e1]
  have x2 : 2 * f * dt n d d - dt n d d ^ 2 ≤ 2 * G := by linarith [p2.trans e1]
  have x3 : dt n d d < 2 * f - R2 := lt_of_pow_lt_pow_left₀ 2 (by linarith) (x1.trans_lt h1)
  have g : ∀ k l : Fin 3, ga n c d k l = 0 := fun k l => by
    have h := hs k l
    unfold alignS at h
    have h : ∑ i : Fin n, Z i k * c i l = ∑ i : Fin n, Z i l * c i k := h
    unfold ga
    rw [sum_range]
    have : ∀ i : Fin n, c i k * d i l - c i l * d i k = Z i l * c i k - Z i k * c i l := fun i => by rw [de, de]; ring
    simp only [this, sum_sub_distrib, h, sub_self]
  refine ⟨Q, d, ⟨fun a => dif_neg (by simp), fun i a => by rw [de]; ring⟩, g 0 1, g 1 2, g 2 0, ?_⟩
  by_contra hc
  have := mul_pos (sub_pos.mpr (not_le.mp hc)) (sub_pos.mpr x3)
  nlinarith

/-- **An alignment that does not increase the distance.** -/
theorem align_near (X Y : Fin n → V) : ∃ Q : V ≃ₗᵢ[ℝ] V, (∀ k l : Fin 3, ∑ i, (Q (Y i) - X i) k * X i l = ∑ i, (Q (Y i) - X i) l * X i k) ∧
    ∑ i, ‖Q (Y i) - X i‖ ^ 2 ≤ ∑ i, ‖Y i - X i‖ ^ 2 := by
  obtain ⟨U, hU, hs, -, hm⟩ := exists_align (fun i => (Y i).ofLp) (fun i => (X i).ofLp)
  let Q := orthEquiv hU
  have hs' : ∀ k l : Fin 3, ∑ i, (Q (Y i)) k * X i l = ∑ i, (Q (Y i)) l * X i k := hs
  refine ⟨Q, fun k l => ?_, ?_⟩
  · simp only [PiLp.sub_apply, sub_mul, sum_sub_distrib, hs' k l, mul_comm (X _ k) (X _ l)]
  · have key : ∀ W : Fin n → V, (∀ i, ‖W i‖ = ‖Y i‖) → ∑ i, ‖W i - X i‖ ^ 2 = ∑ i, (‖Y i‖ ^ 2 + ‖X i‖ ^ 2) - 2 * ∑ i, ⟪X i, W i⟫ := fun W hW => by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [norm_sub_sq_real, hW, real_inner_comm]; ring
    have f : ∀ (W : Fin n → V) (T : Matrix (Fin 3) (Fin 3) ℝ), (∀ i k, W i k = T.mulVec (Y i).ofLp k) →
        ∑ i, ⟪X i, W i⟫ = alignF (fun i => (Y i).ofLp) (fun i => (X i).ofLp) T := fun W T hW => by
      unfold alignF
      refine sum_congr rfl fun i _ => ?_
      rw [← dot_inner, dot]
      exact sum_congr rfl fun k _ => by rw [← hW]
    rw [key (fun i => Q (Y i)) fun i => Q.norm_map _, key Y fun _ => rfl, f Y 1 fun i k => by rw [one_mulVec], f (fun i => Q (Y i)) U fun i k => rfl]
    linarith

end CAP.Slab.Align
