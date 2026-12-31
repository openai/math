module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Clip
import OAI.Analysis.Langlands.ConvCont

/-!
# Autocorrelation and transform bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


variable (F G : Score L)

def tune (s : ℝ) : ℂ := (rev F * G) (jump s)

lemma tune_eq (s) :
    tune F G s = ∫ x : ℝ, ⟪slice (ofAdd x) F, slice (ofAdd (x+s)) G⟫_ℂ := by
  change slice (ofAdd s) (rev F * G) 1 = _
  rw [slice_mul, ← integral_inv_eq_self]
  simp only [inv_inv]
  change (∫ x : ℝ, ((slice ((ofAdd x)⁻¹) (rev F)) * slice (ofAdd (x+s)) G) 1) = _
  congr 1; funext x
  rw [← Frame.rev_inner]
  have h : slice ((ofAdd x)⁻¹) (rev F) = Frame.rev (slice (ofAdd x) F) := by
    ext a; simp [slice_apply,rev_apply,Frame.rev_apply]
  rw [h]

lemma tune_continuous : Continuous (tune F G) :=
  ((rev F).signal.continuous_mulConv (μ := kappa L.G) G.signal).comp
    (by unfold jump; fun_prop : Continuous (jump (L := L)))

lemma tune_signal : IsSignal (tune F G) :=
  line (rev F * G).signal measurable_const

lemma tune_compact : HasCompactSupport (tune F G) := (tune_signal ..).hasCompactSupport

lemma laplace_tune (z) :
    laplace (tune F G) z =
    ⟪total (twist (-conj z) F),total (twist z G)⟫_ℂ := by
  change total (twist z (rev F * G)) 1 = _
  rw [twist_mul, total_mul, twist_rev,total_rev,Frame.rev_inner]

lemma angFT_tune (t) : angFT (tune F G) t = ⟪hatAt t F,hatAt t G⟫_ℂ := by
  simp [angFT, laplace_tune, hatAt]

namespace Score

open MeasureTheory.Langlands

open Complex (exp I)

lemma hatAt_apply (t a) :
    hatAt t F a = ∫ x : ℝ, exp (I*t*x) * F (ofAdd x,a) := rfl

lemma hatAt_bound : ∃ C : ℝ, ∀ t, ‖hatAt t F‖ ≤ C := by
  obtain ⟨u,hu,_,he⟩ := shadow F.signal continuous_fst
  refine ⟨∫ x, u x, fun t => Frame.norm_le _ (fun a => ?_)⟩
  exact norm_integral_le_of_norm_le hu.integrable (ae_of_all _ (fun x => by
    simp only [twist_apply,norm_mul,Complex.norm_exp]
    simpa using he (x,a)))

lemma hatAt_L1 (t) :
    (∫ a, ‖hatAt t F a‖ ∂haarProb L.G) ≤ ∫ p, ‖F p‖ ∂kappa L.G := by
  rw [kappa,integral_prod_symm _ F.signal.integrable.norm]
  apply integral_mono (hatAt t F).signal.integrable.norm F.signal.integrable.norm.integral_prod_right
  intro a
  exact norm_integral_le_of_norm_le (line_int F a).norm (ae_of_all _ (fun x => by
    simp [twist_apply,Complex.norm_exp]))

@[fun_prop] lemma continuous_hatAt : Continuous (fun t => hatAt t F) := by
  obtain ⟨u,hu,hu0,he⟩ := shadow F.signal continuous_fst
  let e (t : ℝ) (x : Beat) := exp (I*t*x.toAdd)
  have one (t x) : ‖e t x‖ = 1 := by simp [e,Complex.norm_exp]
  rw [continuous_iff_continuousAt]
  intro s
  let d (t) := fun x => ‖e t x - e s x‖ * u x
  have di (t) : IsSignal (d t) := hu.continuous_mul (by unfold e; fun_prop)
  have hz : Tendsto (fun t => ∫ x, d t x) (𝓝 s) (𝓝 0) := by
    rw [← show (∫ x, d s x) = 0 by simp [d]]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (1+1)*u x)
      (.of_forall fun t => (di t).measurable.aestronglyMeasurable) ?_
      (hu.integrable.const_mul _) (ae_of_all _ fun x => ?_)
    · refine .of_forall fun t => ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu0 x))]
      exact mul_le_mul_of_nonneg_right (by simpa [one] using norm_sub_le (e t x) (e s x)) (hu0 x)
    · exact (show Continuous (fun t => d t x) by unfold d e; fun_prop).tendsto s
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hz
  intro t
  rw [dist_eq_norm]
  apply Frame.norm_le
  intro a
  change ‖(∫ x, twist (I*t) F (x,a)) - ∫ x, twist (I*s) F (x,a)‖ ≤ _
  rw [← integral_sub (line_int _ _) (line_int _ _)]
  apply norm_integral_le_of_norm_le (di t).integrable
  exact ae_of_all _ (fun x => by
    rw [twist_apply,twist_apply,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (he (x,a)) (norm_nonneg _))

end Score

def mark (p : Spot L) : Score L →ₗ[ℂ] Frame L :=
  p.1.facet.comp (hatAt p.2)

variable (p : Spot L)

lemma coe_mark : ⇑(mark p F) = tiles F p := p.1.coe_facet _

lemma mark_def : mark p F = p.1.facet (hatAt p.2 F) := rfl

lemma mark_mul : mark p (F*G) = mark p F * mark p G := by
  simp [mark_def,hatAt_mul,Mode.facet_mul]

lemma norm_mark_mul :
    ‖mark p (F*G)‖ ≤ ‖mark p F‖ * ∫ z, ‖G z‖ ∂kappa L.G := by
  rw [mark_def,hatAt_mul,Mode.facet_left]
  exact (Frame.contract _ _).trans
    (mul_le_mul_of_nonneg_left (hatAt_L1 G _) (norm_nonneg _))

lemma norm_mark_le : ‖mark p F‖ ≤ ‖hatAt p.2 F‖ := p.1.norm_facet _

@[simp] lemma facet_mark : p.1.facet (mark p F) = mark p F := p.1.idem _

lemma mark_shift (s) : mark p (shift s F) = Complex.exp (Complex.I*p.2*s) • mark p F := by
  simp [mark_def,hatAt_shift]

lemma mark_mate : mark (mate p) (star F) = star (mark p F) := by
  simp [mark_def,mate, hatAt_star,Mode.twin_facet]

lemma mark_bound : ∃ C : ℝ, ∀ p, ‖mark p F‖ ≤ C := by
  obtain ⟨C,h⟩ := hatAt_bound F
  exact ⟨C,fun p => (norm_mark_le F p).trans (h _)⟩

@[fun_prop]
lemma continuous_mark (i : Mode L) : Continuous (fun t => mark (i,t) F) :=
  i.continuous_facet_map.comp F.continuous_hatAt

lemma angFT_tune_cut (i : Mode L) (t) :
    angFT (tune F (i.cut G)) t = ⟪mark (i,t) F, mark (i,t) G⟫_ℂ := by
  simp only [angFT_tune,i.hat_cut,mark_def]
  rw [← i.adjoint,i.idem]

lemma mark_cut (i : Mode L) :
    mark p (i.cut F) = if p.1 = i then mark p F else 0 := by
  simp only [mark_def,i.hat_cut]
  split
  · rename_i h; subst i; exact p.1.idem _
  · rename_i h; exact p.1.facet_ne h _

lemma mark_chord (h : Pulse) (f : Frame L) :
    mark p (chord h f) = angFT h p.2 • p.1.facet f := by simp [mark_def,chord_hat]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
