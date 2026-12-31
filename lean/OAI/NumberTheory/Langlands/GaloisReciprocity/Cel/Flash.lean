module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mist
import OAI.GroupTheory.Langlands.FejerExist
import OAI.Analysis.Langlands.AngularFourierInversion
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# One-sided cell delta
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands GroupTheory.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Mode

def root : Mode L → UDual L.H
  | scalar => 1
  | blank _ => 1
  | wave X _ => X

lemma prism_facet (i : Mode L) (k : FejerKernel L.H) :
    i.facet (prism k) = (k.weight i.root : ℂ) • i.e := by
  have w : k.weight 1 = 1 := by simp [k.weight_eq]
  cases i with
  | scalar => simp [root,w,facet_def,e,Frame.mul_white,mean_prism]
  | blank h => simp [root,w,facet_def,e,prism,Frame.port_mul_blank,mean_glass]
  | wave X h =>
      rw [root,facet_def,e,prism,← port_mul,Film.mul_poly,
        show X.fourier (glass k) = _ from k.fourier X, ← map_smul]
      congr 1
      ext x : 1
      rw [Film.coe_poly,UDual.poly_smul]
      rfl

end Mode

structure Flash (L : Lab) where
  spark : ℕ → Score L
  sunny n : Sunny (spark n)
  fine n : Fine (spark n)
  before n : ∀ z, 0 < z.1.toAdd → spark n z = 0
  tends (p : Spot L) : Tendsto (fun n => mark p (spark n)) atTop (𝓝 p.1.e)
  bound (n) (p : Spot L) : ‖mark p (spark n)‖ ≤ ‖p.1.e‖

lemma flash_exists (L : Lab) : Nonempty (Flash L) := by
  obtain ⟨a,ha,sa,ma,ha'⟩ := soothe (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))
  let u := Pulse.mk (fun x => a (1+x)) (a.signal.comp_homeomorph (Homeomorph.addLeft _))
  have hu : Smooth u := ha.comp (show ContDiff ℝ _ (fun x : ℝ => 1+x) by fun_prop)
  have su : Sunny u := fun x => sa _
  have mu : (∫ x, u x) = 1 := (integral_add_left_eq_self _ _).trans ma
  have be x (h : 0 < x) : u x = 0 := by
    by_contra ne
    have : 1+x < 1 := ha' ne
    linarith
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr n : 0 < r n := by unfold r; positivity
  let v n := (r n)⁻¹ • swell u (r n)
  have eq n t : angFT (v n) t = angFT u (r n*t) := by
    unfold v
    rw [← Complex.coe_smul,Reading.coe_smul,Pi.smul_def,angFT_const_smul,
      swell_ft (hr n),Complex.coe_smul, inv_smul_smul₀ (hr n).ne']
  obtain ⟨k,hk⟩ := exists_fejerApprox L.H
  refine ⟨⟨fun n => chord (v n) (prism (k n)),
    fun n => ((su.swell _).smul (inv_nonneg.mpr (hr n).le)).chord (sunny_prism _),
    fun n => .chord (trig_prism _) ((hu.swell _).smul _),?_,?_,?_⟩⟩
  · intro n z hz
    unfold v
    rw [chord_apply,coe_real_smul,Pi.smul_apply,swell_coe (hr n)]
    dsimp only
    rw [be _ (mul_pos (inv_pos.mpr (hr n)) hz),smul_zero,zero_mul]
  · intro p
    have lim : Tendsto (fun n => angFT (v n) p.2) atTop (𝓝 1) := by
      have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simp_rw [eq]
      simpa [Function.comp_def,angFT_zero,mu] using
        ((continuous_angFT u).tendsto _).comp (ht.mul_const p.2)
    simp_rw [mark_chord,Mode.prism_facet]
    simpa using lim.smul ((hk.tendsto_weight p.1.root).ofReal.smul
      (tendsto_const_nhds (x := p.1.e)))
  · intro n p
    have mass : (∫ x, ‖u x‖) = 1 := by
      apply Complex.ofReal_injective
      simp [← integral_complex_ofReal,su.norm_val,su.lift,mu]
    rw [mark_chord,eq,Mode.prism_facet,norm_smul,norm_smul,
      Complex.norm_of_nonneg ((k n).weight_nonneg _)]
    apply mul_le_of_le_one_left (mul_nonneg ((k n).weight_nonneg _) (norm_nonneg _))
      ((norm_angFT_le ..).trans mass.le) |>.trans
    exact mul_le_of_le_one_left (norm_nonneg _) ((k n).weight_le _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
