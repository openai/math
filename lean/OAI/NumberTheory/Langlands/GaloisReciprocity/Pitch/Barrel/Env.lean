module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel

/-!
Envelope valid with dry and wet ports.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Gr ArithmeticIntersections

variable {R : Arith} [R.Coherent] {E : Base} [E.Valid]
  {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
  {r : Recipe U g κ} {s : Frame U}
  {w : ℝ} {X : Crumb} {W : Window}

namespace Barrel

variable (b : Barrel R E s r)


lemma valid_env : b.env.Valid U r.Y where
  prob := Eventually.of_forall fun i => (b.h i).prob _
  bound := b.haze.mono fun _ hi => hi.some.bounded
  bounded hw := by
    filter_upwards [b.puffy hw] with i ⟨hi,h,e⟩
    rw [e]
    exact (b.h i).puff_bounded h hi
  hop p _ _ hu huw := by
    refine ⟨hu.le.trans huw,hu.le,?_⟩
    filter_upwards [b.puffy hu] with i ⟨hi,h,e⟩
    intro t
    rw [e,e]
    exact (b.h i).puff_hop h p hi huw t
  lower hw := by
    filter_upwards [b.puffy hw] with i ⟨hi,h,e⟩
    intro t
    rw [e]
    exact (b.h i).puff_lower h hi t
  mean hw ε hε := by
    filter_upwards [b.puffy hw,(b.center.mean_error b.modM).eventually
      (ge_mem_nhds hε)] with i ⟨hi,h,e⟩ he
    rw [e]
    exact ((b.h i).puff_mean h hi).trans (add_le_add le_rfl he)
  cost {w} hw := by
    have t := (ENNReal.continuous_ofReal.tendsto _).comp (b.center.cost_error b.modM w)
    rw [ENNReal.ofReal_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [b.puffy hw] with i ⟨hi,h,e⟩
    rw [e]
    exact (b.h i).puff_cost h hi
  box D hx hl := by
    filter_upwards [b.puffy (D.mass_pos.trans hx)] with i ⟨hi,h,e⟩
    intro t; rw [e]
    exact (b.h i).lowerBox h hi hx hl t

lemma dryPort (hx : X.mass < w) :
    b.env.DryPort U r.Y w (wideCrumb X) (r.dBase X) (b.sponge.dry w X) := by
  filter_upwards [b.puffy (X.mass_pos.trans hx)] with i ⟨hi,h,e⟩
  rw [e]
  exact (b.h i).feed h hi (X := grow X) hx

lemma wetPort (hx : X.mass < w) (hp : openSky U g W.p) :
    b.env.WetPort U r.Y w W.p W.a W.b (wideCrumb X) (r.wBase X W) (b.sponge.wet w X W) := by
  filter_upwards [b.puffy (X.mass_pos.trans hx),hp] with i ⟨hi,h,e⟩ hp'
  rw [e]
  rw [Arith.width,max_eq_left (sub_nonneg.mpr W.lt.le)]
  exact (b.h i).feedWet h hi (X := grow X) hx hp'

include b in
lemma warm : r.Warm where
  dry X := Eventually.of_forall fun i => (b.h i).dawn (grow X)
  wet X _ hp := hp.mono fun i hi => (b.h i).dusk (grow X) hi
  dBound X := by
    obtain ⟨w,hw⟩ := exists_gt X.mass
    filter_upwards [b.dryPort hw,b.valid_env.prob,b.valid_env.bound] with i ht hp hb
    exact ht.bounded hp hb
  wBound X W h := by
    obtain ⟨w,hw⟩ := exists_gt X.mass
    filter_upwards [b.wetPort (W := W) hw h,b.valid_env.prob,b.valid_env.bound] with i ht hp hb
    exact ht.bounded hp hb

end Barrel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
