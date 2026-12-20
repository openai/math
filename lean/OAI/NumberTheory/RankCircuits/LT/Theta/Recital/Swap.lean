module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Print
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

open Auto GL2 MeasureTheory
open scoped ComplexOrder

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} {j : Y → ℂ} {f : Ade L → ℂ}

lemma Print.integral (hf : Print f) {η : Y → Ade L} (c : Continuous η)
    (i : Integrable j μ) :
    (∫ y, j y * leaf f (η y) ∂μ) = ∑' a : L, ∫ y, j y * f (η y + Ade.diag a) ∂μ := by
  have : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
  let F (a : L) (y : Y) := j y * f (η y + Ade.diag a)
  have m a : AEStronglyMeasurable (F a) μ :=
    i.aestronglyMeasurable.mul (hf.cont.comp (c.add continuous_const)).aestronglyMeasurable
  have s y : HasSum (fun a => F a y) (j y * leaf f (η y)) :=
    ((hf.summable (η y)).hasSum).mul_left _
  symm
  refine (hasSum_integral_of_dominated_convergence (fun a y => ‖F a y‖) m
    (fun _ => .of_forall (fun _ => le_rfl))
    (.of_forall fun y => (s y).summable.norm) ?_ (.of_forall s)).tsum_eq
  obtain ⟨C,e⟩ := hf.abs_bound
  apply (i.norm.mul_const C).mono' (AEStronglyMeasurable.tsum (fun a => (m a).norm))
  filter_upwards with y
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  simp only [F,norm_mul,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (e _) (norm_nonneg _)

variable [SecondCountableTopology Y]

lemma Print.swap (hf : Print f) {η : Y → Ade L} (c : Continuous η)
    (jcont : Continuous j) (i : Integrable j μ) :
    (∫ y, j y ∂μ) * holoMean L (leaf f) =
      holoMean L (fun x => ∑' a : L, ∫ y, j y * f (η y + x + Ade.diag a) ∂μ) := by
  have d : Amp.Dominated μ (fun x y => j y * leaf f (η y + x)) := by
    obtain ⟨C,e⟩ := hf.bound
    exact ⟨(jcont.comp continuous_snd).mul (hf.continuous.comp
      ((c.comp continuous_snd).add continuous_fst)), fun _ _ => ⟨_,i.norm.mul_const C,
        .of_forall fun y x _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (e _) (norm_nonneg _)⟩⟩
  simp_rw [← show ∀ x, (∫ y, j y * leaf f (η y + x) ∂μ) = _ from
    fun x => hf.integral (η:=fun y => η y + x) (c.add continuous_const) i]
  rw [← integral_mul_const, Amp.integral_swap _ d]
  congr 1
  funext y
  rw [Amp.eval_left _ _ (show Continuous (fun x => leaf f (η y + x)) from
    hf.continuous.comp (continuous_const.add continuous_id')),
      holoMean_shift hf.continuous (leaf_periodic _)]

variable [AddCommGroup Y] [IsTopologicalAddGroup Y]
  [LocallyCompactSpace Y] [T2Space Y] [Measure.IsAddHaarMeasure μ]

/-- A local integral zero kills global period mean. -/
lemma Print.mute (hf : Print f)
    (τ : Y →+ Ade L) (ct : Continuous τ) {z : Ade L → Y} (cz : Continuous z)
    (shift : ∀ x y, z (x + τ y) = z x + y)
    (cj : Continuous j) (i : Integrable j μ) (zero : (∫ y, j y ∂μ) = 0)
    (fac : ∀ x, ∃ a : ℂ, ∀ y, f (x + τ y) = a * j (z x + y)) :
    holoMean L (leaf f) = 0 := by
  choose k hk using fac
  have e x : f x = k x * j (z x) := by simpa using hk x 0
  by_cases hz : ∀ y, j y = 0
  · have zeroFn : leaf f = fun _ => 0 := by funext x; simp [leaf,e,hz]
    rw [zeroFn,holoMean_const]
  push Not at hz
  obtain ⟨w,hw⟩ := hz
  have ee x : k x = f (x + τ (w - z x)) / j w := by
    rw [hk, add_sub_cancel, mul_div_cancel_right₀ _ hw]
  have c : Continuous k := by
    rw [show k = _ from funext ee]
    exact (hf.cont.comp (continuous_id'.add (ct.comp (continuous_const.sub cz)))).div_const _
  have flat x y : k (x + τ y) = k x := by
    rw [ee,ee x,shift,add_assoc,← map_add,show y + (w - (z x + y)) = w - z x by abel]
  let h y : ℂ := ‖j y‖
  have ch : Continuous h := Complex.continuous_ofReal.comp cj.norm
  let g x := k x * h (z x)
  have pg : Print g := hf.mono (c.mul (ch.comp cz)) (fun x => by simp [g,h,e x])
  have m : (∫ y, h y ∂μ) ≠ 0 := by
    rw [show h = _ from rfl,integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (integral_pos_of_integrable_nonneg_nonzero
      cj.norm i.norm (fun _ => norm_nonneg _) (norm_ne_zero_iff.mpr hw)).ne'
  have s : Continuous (fun y => τ (-y)) := ct.comp continuous_neg
  apply (mul_eq_zero.mp _).resolve_left m
  rw [hf.swap s ch i.norm.ofReal, ← show (∫ y, j y ∂μ) * holoMean L (leaf g) = 0 from
    by rw [zero, zero_mul], pg.swap s cj i]
  congr 1
  funext x
  congr 1
  funext a
  simp_rw [add_assoc,add_comm (τ _)]
  conv_rhs => rw [← integral_sub_left_eq_self _ _ (z (x + Ade.diag a))]
  congr 1
  funext y
  simp only [hk,g,shift,flat,← sub_eq_add_neg,sub_sub_cancel]
  ring

end Theta
end OAI.NumberTheory.RankCircuits.LT
