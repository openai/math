module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Shelter
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Translate signals. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup Profile

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {E : (TimeGroup K → ℝ) → ℝ≥0∞}

lemma sub_profile (F G : Profile K) : F.profile - G.profile = (F-G).profile := by
  ext; simp only [Profile.sub_apply, profile_apply, ← mul_sub]
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]

def wing (s : ℝ) (F : Profile K) :=
  (F.left (ofAdd s,1)).profile

lemma wing_apply (s : ℝ) (F : Profile K) (x : ℝ) (a : K) :
    wing s F (ofAdd x,a) = Real.exp (-x/2) * F (ofAdd (x-s),a) := by
  simp [wing, sub_eq_neg_add]

lemma wing_reads {F : Profile K} (h : Reads l.mark F) (s) : Reads l.mark (wing s F) := by
  intro x a b hab
  rw [← ofAdd_toAdd x, wing_apply, wing_apply, h _ a b hab]

lemma sub_wing (s) (F G : Profile K) : wing s F - wing s G = wing s (F-G) := by
  rw [wing, wing, wing, sub_profile, left_sub]

private lemma wing_pole (s) (F G : Profile K) :
    (wing s F).mass * (wing s G).moment = F.profile.mass * G.profile.moment := by
  simp only [wing, profile, moment_eq_mass_weight, weight_weight]
  simp only [weight_left, mass_smul, mass_left, Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  ring_nf; simp

lemma wing_allow (h : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.IsEnergy E) {s} {F G : Profile K} {x}
    (hx : Allow E (wing s F) (wing s G) x) : Allow E F.profile G.profile x := by
  have en (F : Profile K) (z) : E (F.left z) = E F := h.mul_left F.isSignal F.nonneg z⁻¹
  unfold Allow rebate at hx ⊢
  rw [sub_wing, sub_wing, wing_pole, wing_pole] at hx
  rw [sub_profile, sub_profile]
  simpa only [wing, signal_sup, signal_inf, signal_profile, ← left_sup,
    ← left_inf, en] using hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
