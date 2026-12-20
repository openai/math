module

public import OAI.NumberTheory.ShaAV.SF.Activation.Uncolored
public import OAI.NumberTheory.ShaFiniteness.Activation.Canvas

/- Modified from ShaFiniteness.Activation.Canvas; see also credits in ShaFiniteness. -/

/-!
# Recipes give uncolored slot cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage.Obj Function

variable [TapeTheory]

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC

variable [FlagTheory.{1}] {u : ParamV} {d : ActDataV u}
variable {c : SceneV d} {I J : Finset ℕ}

lemma spec_stable_realize (Z : c.S.states) :
    SpecAction.Stable d.n c.P.vert (c.S.realize c.slot Z) := by
  intro f hf hp
  exact (c.S.tie.stable_view_iff _ (c.S.good Z) hf).mpr ((c.S.inv Z).stable hf hp)

lemma still_proj {f : d.script.R} (hf : f.Rat d.n) (hp : f.Pure) :
    c.Still I (c.P.vert f).range := by
  intro g _
  rw [← Hom.map_top]
  have h : c.P.vert (Op.gate g) * c.P.vert f = c.P.vert f * c.P.vert (Op.gate g) := by
    rw [← c.P.vert_mul (Op.rat_gate _) hf, ← c.P.vert_mul hf (Op.rat_gate _),
      (hp.commute g).eq]
  exact Hom.Stable.top.map h

variable [PriceTheory]

lemma uncolored_proj {f : d.script.R} (hf : f.Rat d.n) (hp : f.Pure) :
    c.Uncolored I J (c.P.vert f).range :=
  .factor (still_proj hf hp) f.rank fun Z =>
    (c.full.specRank.len_map (spec_stable_realize Z) hf hp).2

variable (T : c.Tensor) (dI : Disjoint I J)

include T in
lemma still_recipe {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Still I (c.S.view c.slot Z) :=
  fun _ hg => (c.S.tie.stable_view_iff _ hz.fine.good (Op.rat_gate _)).mpr
    (hz.stable_gate (c.S.calibrated T.tensor) hg disjoint_compl_right)

include T dI in
lemma uncolored_recipe {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Uncolored I J (c.S.view c.slot Z) := by
  induction hz with
  | bot => rw [c.S.view_bot]; exact .bot
  | top => rw [c.S.view_top]; exact .top
  | ray hz r =>
    refine ⟨still_recipe T (.ray hz r), fun {x} hx => ?_⟩
    rw [c.S.eval_raw, c.S.cut_rawFlag]
    have hb := T.ch_on (c.site.meter.ch_eval hz)
    have he := T.block.pair_eq (Finset.disjoint_coe.mpr dI.symm)
      (hx.on T) (T.block.on_indic.mpr (hb r))
    rw [hx.len_zero, zero_mul] at he
    change pair _ (indic (c.S.realize _ _)) = _
    rw [indic, ← c.embed.toPush.push_ind, c.embed.pair_push]
    exact mul_eq_zero_of_right _ he
  | proj hf hp _ =>
    rw [← Hom.map_top, c.S.tie.view_map _ c.S.good_top hf.rat, c.S.view_top]
    exact uncolored_proj hf.rat hp

  | @map f hf Z hz ih =>
    refine ⟨still_recipe T (.map hf hz), fun {x} hx => ?_⟩
    rw [c.S.tie.view_map _ hz.fine.good hf.rat]
    have he : warp (c.P.vert f) (c.showFlag x) = c.showFlag x :=
      c.warp_show (d.script.rat_lift hf.rat) (fun _ => hf.supp)
        (fun _ hg => hx.fixed hg (Finset.disjoint_coe.mpr dI))
    rw [← he, ← warp_indic (c.S.vert_bijective _ hf.rat hf.bij), pair_warp]
    exact ih.zero hx
  | inf h k ih ik =>
    rw [c.S.tie.view_inf _ h.fine.good k.fine.good]
    exact (ih.inf_sup T dI ik).1
  | sup h k ih ik =>
    rw [c.S.tie.view_sup _ h.fine.good k.fine.good]
    exact (ih.inf_sup T dI ik).2

end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
