module

public import OAI.NumberTheory.RankCircuits.GWidth
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute

/- This code adapts `OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry`.
Credit goes to its authors and the Euclidean tensor references cited there,
particularly Spectral Books. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian


open MeasureTheory ProbabilityTheory Filter Topology OAI.NumberTheory.Transcendence
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "μE" => (stdGaussian E)

def perim3 (a b c : E) := (dist a b + dist b c + dist c a) / 2

lemma integ (x : E) : Integrable (fun g => ⟪x, g⟫) μE :=
  IsGaussian.integrable_dual μE (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : E) :
    (μE).map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : E) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μE) = 2 * ‖x‖ := by
  have h : (μE).map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂μE, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset E}

def support (s : Finset E) (g : E) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

omit [BorelSpace E] in
lemma width_eq (s : Finset E) :
    gwidth s = √(2 * Real.pi) * ∫ g, support s g ∂μE := by
  unfold gwidth
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun g => ?_))
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp [support]
  have := h.to_subtype
  rw [support,dite_eq_left h]
  apply le_antisymm
  · exact ciSup_le fun x => Finset.le_sup' (fun y => ⟪y,g⟫) x.2
  · exact Finset.sup'_le _ _ (fun x hx =>
      le_ciSup (Set.finite_range (fun y : s => ⟪(y:E),g⟫)).bddAbove ⟨x,hx⟩)

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_one (x g : E) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins [DecidableEq E] (hs : s.Nonempty) (x g : E) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : E} (hx : x ∈ s) (g : E) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

end

lemma integrable (s : Finset E) : Integrable (support s) μE := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle [DecidableEq E] (a b c : E) :
    gwidth {a, b, c} = perim3 a b c := by
  let s : Finset E := {a, b, c}
  have eq (g : E) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have sym : MeasurePreserving (fun g => -g) μE μE :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μE :=
    (sym.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μE) = ∫ g, support s g ∂μE := by
    rw [← integral_map sym.measurable.aemeasurable (f := support s)
      (by rwa [sym.map_eq]), sym.map_eq]
  have heq := integral_congr_ae (μ := μE) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μE :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change gwidth s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair [DecidableEq E] (a b : E) : gwidth {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_le (hs : s.Nonempty) (g : E) (b : ℝ) :
    support s g ≤ b ↔ ∀ x ∈ s, ⟪x,g⟫ ≤ b := by
  rw [support, dite_eq_left hs, Finset.sup'_le_iff]

lemma attains (hs : s.Nonempty) (g : E) :
    ∃ x ∈ s, support s g = ⟪x,g⟫ := by
  rw [support,dite_eq_left hs]
  exact Finset.exists_mem_eq_sup' hs _

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
