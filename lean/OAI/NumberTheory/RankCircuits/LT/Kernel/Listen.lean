module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.VoiceSpace

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped InnerProductSpace
attribute [local instance] room_light room_open
variable [Fact (0 < s)]
variable {A T D : Amp (GL2 (Ade K))}

private def row (a : Soft s A) (x : G) : voices K s :=
  ⟨fun y => star (sheet s A x y), by
    obtain ⟨M,h⟩ := a.bound
    exact ⟨(continuous_sheet s A continuous_const continuous_id).star,
      fun γ y => congrArg star (sheet_row s A x γ y),
      M,fun y => (norm_star _).trans_le (h x y)⟩⟩

namespace Soft

variable (a : Soft s A)

/-- Riesz vector for evaluating the amplitude action at x. -/
def tap (x : G) : Ear K s := mic (row a x)

lemma tap_test (x : G) (f : voices K s) :
    ⟪a.tap x, mic f⟫_ℂ = (sound s A f).val x := by
  rw [tap, mic_inner, sound_val]
  simpa only [row, star_star] using sheet_acts s a.smooth
    (audible f).cont (audible f).periodic x

lemma tap_mic (x : G) : ∃ f, a.tap x = mic f := by
  exact ⟨row a x, by rw [tap]⟩

lemma tap_pair (b : Soft s T) (x y : G) :
    ⟪a.tap x, b.tap y⟫_ℂ = sheet s (A * star T) x y := by
  rw [tap, tap, mic_inner, sheet_product s a.smooth b.smooth.star]
  simp only [row, star_star, sheet_star s b.smooth]

lemma tap_period (γ) (x : G) : a.tap (wall K s γ * x) = a.tap x := by
  unfold tap
  exact congrArg mic (Subtype.ext (funext fun y => congrArg star (sheet_col s A y γ x)))

lemma tap_cont : Continuous a.tap := by
  rw [continuous_iff_continuousAt]
  intro y
  have c : Continuous (fun x => ⟪a.tap x - a.tap y,a.tap x - a.tap y⟫_ℂ) := by
    simp_rw [inner_sub_left, inner_sub_right, tap_pair]
    exact ((continuous_sheet s _ continuous_id continuous_id).sub
      (continuous_sheet s _ continuous_id continuous_const)).sub
      ((continuous_sheet s _ continuous_const continuous_id).sub continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [inner_self_eq_norm_sq_to_K] using c.norm.sqrt.tendsto y

lemma tap_sq : ∃ M : ℝ, ∀ x, ‖a.tap x‖^2 ≤ M := by
  have both : Soft s (star A) := by
    obtain ⟨M,h⟩ := a.bound
    exact ⟨a.smooth.star,M,fun x y => by rw [sheet_star s a.smooth, norm_star]; exact h y x⟩
  obtain ⟨M,h⟩ := (both.left A).bound
  refine ⟨M, fun x => ?_⟩
  have b := h x x
  rw [← tap_pair a a] at b
  simpa [inner_self_eq_norm_sq_to_K] using b

end Soft

end OAI.NumberTheory.RankCircuits.LT.Kernel
