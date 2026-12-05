module

public import OAI.Yamabe.Sobolev.Hartley
public import OAI.Yamabe.Sobolev.Modes
public import OAI.Yamabe.Sobolev.EvalDefs

namespace OAI

public section

noncomputable section

open Filter MeasureTheory Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

attribute [local instance] unitAddCircle_probability

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {s : ℝ} {f : UnitAddTorus ι → E}

lemma weightedSquareSummable_zero_hartleyCoefficient (hf : Continuous f) :
    WeightedSquareSummable 0 (hartleyCoefficient f) := by
  obtain ⟨_, -, h⟩ := parseval_comparison ι E
  simpa [WeightedSquareSummable] using (h f hf).1

lemma parseval_comparison_modes (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : UnitAddTorus ι → E}, Continuous f →
      ∀ {u : Modes ι E 0}, u.coef = hartleyCoefficient f →
        ‖u‖^2 ≤ C * (∫ x, ‖f x‖^2) ∧ (∫ x, ‖f x‖^2) ≤ C * ‖u‖^2 := by
  obtain ⟨C,hC,h⟩ := parseval_comparison ι E
  refine ⟨C,hC,fun {f} hf {u} hu => ?_⟩
  simpa only [u.norm_sq, hu, frequencyWeight_zero, one_mul] using (h f hf).2

private def modeOf₀ : C(UnitAddTorus ι,E) →ₗ[ℝ] Modes ι E 0 where
  toFun f := ⟨hartleyCoefficient f, weightedSquareSummable_zero_hartleyCoefficient f.continuous⟩
  map_add' a b := Modes.coef_injective (hartleyCoefficient_add a.continuous b.continuous)
  map_smul' r f := Modes.coef_injective (hartleyCoefficient_smul r f)

def modeOfL : C(UnitAddTorus ι,E) →L[ℝ] Modes ι E 0 :=
  modeOf₀.mkContinuousOfExistsBound (by
    obtain ⟨C,hC,h⟩ := parseval_comparison_modes ι E
    refine ⟨Real.sqrt C, fun f => (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [mul_pow, Real.sq_sqrt hC]
    refine (h f.continuous rfl).1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa using integral_mono (μ := (volume : Measure (UnitAddTorus ι)))
      (integrable_torus (f.continuous.norm.pow 2)) (integrable_const (‖f‖^2)) (fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2))

lemma coef_modeOfL (u : C(UnitAddTorus ι,E)) : (modeOfL u).coef = hartleyCoefficient u := by rfl

namespace Modes

variable (hs : (Fintype.card ι : ℝ) / 2 < s)

lemma hartleyCoefficient_eval (a : Modes ι E s) (hs : (Fintype.card ι : ℝ) / 2 < s) :
    hartleyCoefficient a.eval = a.coef := hartleyCoefficient_synthesize (a.summable_coef hs)

lemma continuous_eval (a : Modes ι E s) (hs : (Fintype.card ι : ℝ) / 2 < s) :
    Continuous a.eval := continuous_synthesize (a.summable_coef hs)

include hs

lemma eval_injective : Function.Injective (eval (ι:=ι) (E:=E) (s:=s)) := by
  intro a b h
  refine coef_injective ?_
  rw [← a.hartleyCoefficient_eval hs, ← b.hartleyCoefficient_eval hs, h]

lemma eval_eq (hf : Continuous f) {a : Modes ι E s} (h : a.coef = hartleyCoefficient f) :
    a.eval = f :=
  hartleyCoefficient_ext (a.continuous_eval hs) hf ((a.hartleyCoefficient_eval hs).trans h)

lemma eval_add (a b : Modes ι E s) : (a+b).eval = a.eval + b.eval := by
  refine eval_eq hs ((a.continuous_eval hs).add (b.continuous_eval hs)) ?_
  rw [coef_add, hartleyCoefficient_add (a.continuous_eval hs) (b.continuous_eval hs), a.hartleyCoefficient_eval hs, b.hartleyCoefficient_eval hs]

lemma eval_smul (r : ℝ) (a : Modes ι E s) : (r • a).eval = r • a.eval := by
  refine eval_eq hs ((a.continuous_eval hs).const_smul r) ?_
  rw [coef_smul, hartleyCoefficient_smul, a.hartleyCoefficient_eval hs]

lemma eval_map (L : E →L[ℝ] F) (a : Modes ι E s) :
    (map L a).eval = fun t => L (a.eval t) := by
  refine eval_eq hs (L.continuous.comp (a.continuous_eval hs)) ?_
  simp [Function.comp_def, hartleyCoefficient_clm (a.continuous_eval hs), a.hartleyCoefficient_eval hs]

private def eval₀ : Modes ι E s →ₗ[ℝ] C(UnitAddTorus ι,E) where
  toFun a := ⟨a.eval, a.continuous_eval hs⟩
  map_add' a b := ContinuousMap.ext (congrFun (eval_add hs a b))
  map_smul' r a := ContinuousMap.ext (congrFun (eval_smul hs r a))

def toContinuous : Modes ι E s →L[ℝ] C(UnitAddTorus ι,E) :=
  (eval₀ hs).mkContinuous (2 * Real.sqrt (∑' n : ι → ℤ, (frequencyWeight (-s) n)^2)) (by
    intro a
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.tsum_norm_coef_le hs) (by norm_num))
    change ‖∑' n, cas n t • a.coef n‖ ≤ _
    exact tsum_of_norm_bounded ((a.summable_norm_coef hs).hasSum.mul_left 2)
      (fun n => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_cas_le n t) (norm_nonneg _)))

@[simp]
lemma coe_toContinuous (a : Modes ι E s) :
    ⇑(toContinuous hs a) = a.eval := by rfl

lemma continuous_eval_uncurry :
    Continuous (fun p : Modes ι E s × UnitAddTorus ι => p.1.eval p.2) :=
  ((toContinuous hs).continuous.comp continuous_fst).eval continuous_snd

end Modes

lemma eval_modeOf (hs : (Fintype.card ι : ℝ) / 2 < s) (hf : Continuous f)
    (h : WeightedSquareSummable s (hartleyCoefficient f)) : (modeOf s f).eval = f :=
  Modes.eval_eq hs hf (coef_modeOf h)

end Yamabe.Sobolev

end

end

end OAI
