import N19.Model

/-! # The statements about the reference configuration

`S06` (A06 of the blueprint), proved in `Certificates/Candidate/Main.lean`, and the main theorem in the notation of `N19/Model.lean`. -/

namespace N19
noncomputable section

/-- The critical points of the energy of the reference family in a small box. -/
def Critical (p : Fin 9 → ℝ) : Prop :=
  (∀ k, |p k - (![642078, -200617, -352838, 575627, 957057, 464057, 510645, 965656, -98586] : Fin 9 → ℝ) k / 10 ^ 6| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => F (Function.update p k t)) 0 (p k)

/-- Lower ends of intervals of length `10^(-100)` for the parameters and for the energy. -/
def p0 : Fin 9 → ℝ := fun k => (![
  6420782163775520110489288922519800542256312976138107447194567058902898809378130133608815660606353816,
  -2006167389107163612097153170184602065134963408620321352577107459241000789163058053257893114718001450,
  -3528375085769868244725105146476752362641310256037426713785065186162842350601629497057453005522918373,
  5756274404556409594004997099474104806273719214405965515043512511817651834342434212756634625825195783,
  9570565789587716322275371766627163761176976005982405420798779434846918780362335171242159503403885270,
  4640572784535719359229217423382864050559745115566356480996142149849674124442637915520956716423513003,
  5106453310495433081533506099862119203661693528647915828483616704677530332416322860259325412750789541,
  9656559595549660746908469960421078835476533019980538975559552660092676543845367490550327616389377454,
  -985856209952215173382464170153852649930583866254567683066184697631712433346687569526321444973204117] : Fin 9 → ℝ) k / 10 ^ 100
def e0 : ℝ := 1350894675566793420235869021011066278517068376438489641467259976442312359136922882626781287757067835785 / 10 ^ 100

/-- The maps of the symmetry group: changes of the signs of the first two coordinates. -/
def Symm4 (R : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∀ v : V, R v 0 = s * v 0 ∧ R v 1 = t * v 1 ∧ R v 2 = v 2

/-- A06 with the digits of T01. -/
def S06 : Prop := ∃ p : Fin 9 → ℝ, Critical p ∧ (∀ q, Critical q → q = p) ∧
  (∀ k, p0 k < p k ∧ p k < p0 k + 1 / 10 ^ 100) ∧ e0 < F p ∧ F p < e0 + 1 / 10 ^ 100 ∧ admissible (conf p) ∧
  ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf p) = Set.range (conf p) ↔ Symm4 R

/-- The statement of the main theorem (`Showcase.lean`, `Challenge.lean`): `S06`, and the configuration is the unique minimizer
of the energy up to orthogonal maps and relabelling. -/
def Thm19 : Prop := ∃ p : Fin 9 → ℝ, Critical p ∧ (∀ q, Critical q → q = p) ∧
  (∀ k, p0 k < p k ∧ p k < p0 k + 1 / 10 ^ 100) ∧ e0 < F p ∧ F p < e0 + 1 / 10 ^ 100 ∧ admissible (conf p) ∧
  (∀ Y : Config, admissible Y → F p ≤ energy Y ∧ (energy Y = F p ↔ Congruent Y (conf p))) ∧
  ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf p) = Set.range (conf p) ↔ Symm4 R

end
end N19
