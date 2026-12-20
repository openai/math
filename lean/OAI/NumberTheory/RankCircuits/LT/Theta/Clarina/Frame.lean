module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Twin
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Sustain
import Mathlib.Topology.Algebra.Group.Units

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
open scoped NNReal

variable (v : Spot K none) (h : v.deg = 2)

include h in
lemma split_arch : t.Split v := by
  obtain ⟨w⟩ := t.over_nonempty v
  by_contra hs
  have e := t.deg w.property
  rw [h, Flight.stretch,ite_eq_right hs,t.two] at e
  have := w.val.arch_cases
  omega

def glass (w : t.Over v) : w.val.F ≃+* ℂ :=
  (t.splitEquiv w.property (t.split_arch v h)).symm.trans (v.cplx h)

lemma glass_apply (w : t.Over v) (x : w.val.F) :
    t.glass v h w x = v.cplx h (t.NSpot w.property x) :=
  congrArg _ (t.splitEquiv_symm ..)

lemma norm_glass (w : t.Over v) (x : w.val.F) :
    ‖t.glass v h w x‖ = ‖x‖ := by
  rw [glass_apply,Spot.norm_cplx,Flight.norm_NSpot,Flight.stretch,ite_eq_left (t.split_arch v h),pow_one]

def pane (w : t.Over v) : t.J v →+* ℂ :=
  (t.glass v h w).toRingHom.comp (Pi.evalRingHom _ w)

def origin : t.Over v := Classical.choice (t.over_nonempty v)

@[no_expose] def frame : t.J v →+* ℂ × ℂ :=
  (t.pane v h (t.origin v)).prod
    (t.pane v h (t.twin v (t.origin v)))

lemma frame_apply (x : t.J v) :
    t.frame v h x =
      (t.glass v h (t.origin v) (x (t.origin v)),
       t.glass v h (t.twin v (t.origin v)) (x (t.twin v (t.origin v)))) := by rfl

lemma frame_norm (x : t.J v) : ‖t.frame v h x‖ = ‖x‖ := by
  rw [frame_apply,Prod.norm_def]
  dsimp only
  rw [norm_glass,norm_glass,norm_twins t v (t.origin v) x]

lemma frame_iso : Isometry (t.frame v h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm,← map_sub,frame_norm,dist_eq_norm]

lemma frame_surj : Function.Surjective (t.frame v h) := by
  let w := t.origin v
  let w' := t.twin v w
  have ne := t.twin_ne v (t.split_arch v h) w
  rintro ⟨x,y⟩
  obtain ⟨x,rfl⟩ := (t.glass v h w).surjective x
  obtain ⟨y,rfl⟩ := (t.glass v h w').surjective y
  use t.pick v w x * t.pick v w' y
  rw [frame_apply]
  change (t.glass v h w (_ * _), t.glass v h w' (_ * _)) = _
  rw [pick_self,pick_self,pick_ne _ _ ne.symm,pick_ne _ _ ne,mul_one,one_mul]

@[fun_prop] lemma continuous_frame : Continuous (t.frame v h) :=
  (t.frame_iso v h).continuous

lemma frame_emb : IsClosedEmbedding (t.frame v h) := (t.frame_iso v h).isClosedEmbedding

lemma frame_q (x : t.J v) :
    v.cplx h (t.q v x) = (t.frame v h x).1 * (t.frame v h x).2 := by
  rw [frame_apply]
  dsimp only
  rw [glass_apply,glass_apply,t.q_twins v (t.split_arch v h) (t.origin v),map_mul]

lemma frame_cross (x y : t.J v) :
    v.cplx h (t.cross v x y) =
      (t.frame v h x).1 * (t.frame v h y).2 + (t.frame v h x).2 * (t.frame v h y).1 := by
  have e : t.cross v x y = t.q v (x+y) - t.q v x - t.q v y := by rw [q_add]; ring
  rw [e,map_sub,map_sub,frame_q,frame_q,frame_q,map_add,Prod.fst_add,Prod.snd_add]
  ring

lemma frame_vol : ∃ c : ℝ≥0, (t.breath v).map (t.frame v h) = c • volume := by
  have : Measure.IsAddHaarMeasure ((t.breath v).map (t.frame v h)) :=
    Measure.isAddHaarMeasure_map _ (t.frame v h).toAddMonoidHom
      (t.continuous_frame v h) (t.frame_surj v h) (t.frame_emb v h).tendsto_cocompact
  rw [Measure.volume_eq_prod]
  exact ⟨_,Measure.isAddLeftInvariant_eq_smul ..⟩

lemma frame_shift :
    ∃ U : ℂˣ → (t.J v)ˣ, Continuous U ∧ ∀ z, t.frame v h (U z) = ((z : ℂ),1) := by
  choose f hf using fun z : ℂˣ => t.frame_surj v h ((z : ℂ),1)
  have cf : Continuous f := by
    apply (t.frame_emb v h).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,hf]
    fun_prop
  have hx (z z' : ℂˣ) (e : z*z'=1) : f z * f z' = 1 := by
    apply (t.frame_iso v h).injective
    rw [map_mul,map_one,hf,hf]
    exact Prod.ext (congrArg Units.val e) (one_mul _)
  exact ⟨fun z => ⟨f z, f z⁻¹,hx _ _ (mul_inv_cancel _),hx _ _ (inv_mul_cancel _)⟩,
    Units.continuous_iff.mpr ⟨cf,cf.comp continuous_inv⟩,hf⟩

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
