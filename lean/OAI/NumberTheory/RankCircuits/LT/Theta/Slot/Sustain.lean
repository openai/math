module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Pulse
public import OAI.NumberTheory.RankCircuits.LT.Base.Scale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)


open MeasureTheory
open scoped ENNReal

variable (v : Spot K r)

@[no_expose] def breath : Measure (t.J v) := Measure.pi (fun _ => Measure.addHaar)

instance : Measure.IsAddHaarMeasure (t.breath v) := by unfold breath; infer_instance

lemma slot_mass (x : t.J v) :
    v.mass (t.q v x) = ∏ w : t.Over v, w.val.mass (x w) := by
  rw [q_prod, Spot.mass,norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun w _ => Spot.normMap_mass ..

lemma eval_unit (u : (t.J v)ˣ) (w : t.Over v) : u.val w ≠ 0 :=
  (u.isUnit.map (Pi.evalRingHom (fun a : t.Over v => a.val.F) w)).ne_zero

lemma q_unit (u : (t.J v)ˣ) : t.q v u.val ≠ 0 := (t.qU v u).ne_zero

lemma mass_unit (u : (t.J v)ˣ) : 0 < v.mass (t.q v u.val) :=
  pow_pos (norm_pos_iff.mpr (t.q_unit v u)) _

lemma scale (u : (t.J v)ˣ) :
    t.breath v = ENNReal.ofReal (v.mass (t.q v u.val)) • (t.breath v).map (u.val * ·) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop)
      (MeasurableSet.univ_pi hs)]
  have : (u.val * ·) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun w => (u.val w * ·) ⁻¹' s w) := rfl
  rw [this,breath,Measure.pi_pi,slot_mass,ENNReal.ofReal_prod_of_nonneg,
      ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Spot.measure_mul _ _ (t.eval_unit v u w),
      Set.image_preimage_eq _]
    exact mul_left_surjective₀ (t.eval_unit v u w)
  intro w _
  exact pow_nonneg (norm_nonneg _) _

lemma scale_setIntegral (u : (t.J v)ˣ) (S : Set (t.J v)) (f : t.J v → ℂ) :
    (∫ x in S, f x ∂(t.breath v)) =
      v.mass (t.q v u.val) * ∫ x in (u.val * ·) ⁻¹' S, f (u.val * x) ∂(t.breath v) := by
  have hm : MeasurableEmbedding (u.val * ·) :=
    (Homeomorph.smul (α:=t.J v) u).measurableEmbedding
  conv_lhs => rw [t.scale v u]
  rw [Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (t.mass_unit v u).le, Complex.real_smul,
      hm.setIntegral_map]

lemma scale_integral (u : (t.J v)ˣ) (f : t.J v → ℂ) :
    (∫ x, f x ∂(t.breath v)) =
      v.mass (t.q v u.val) * ∫ x, f (u.val * x) ∂(t.breath v) := by
  simpa using t.scale_setIntegral v u Set.univ f

lemma scale_integrable (u : (t.J v)ˣ) {f : t.J v → ℂ}
    (hf : Integrable f (t.breath v)) :
    Integrable (fun x => f (u.val*x)) (t.breath v) := by
  have hm : MeasurableEmbedding (u.val * ·) :=
    (Homeomorph.smul (α:=t.J v) u).measurableEmbedding
  rw [t.scale v u,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (t.mass_unit v u)).ne' ENNReal.ofReal_ne_top,
    hm.integrable_map_iff] at hf
  exact hf

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
