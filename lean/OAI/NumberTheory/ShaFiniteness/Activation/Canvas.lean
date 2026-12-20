module

public import OAI.NumberTheory.ShaFiniteness.Activation.Uncolored
public import OAI.NumberTheory.ShaFiniteness.Arch.Model
public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
# Recipes give uncolored slot cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage.Obj Function

variable [TapeTheory] {D : Script}

namespace FS

lemma vert_bijective (S : FS D) (s : S.menu) {f : D.R} (h : f.Rat D.n)
    (hb : Bijective (S.tape.act f)) : Bijective ((S.slot s).vert f) := by
  constructor
  · have he := S.tie.view_comap s S.good_bot h
    have k := Hom.ker_eq_bot.mpr hb.1
    rw [Hom.comap_bot, k, S.view_bot] at he
    exact Hom.ker_eq_bot.mp he.symm
  · have he := S.tie.view_map s S.good_top h
    have k := Hom.range_eq_top.mpr hb.2
    rw [Hom.map_top, k, S.view_top] at he
    exact Hom.range_eq_top.mp he.symm

end FS

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC

variable [FlagTheory.{1}] {E : Geo} {u : Param} {d : ActData E u}
variable {c : Scene d} {I : Finset ℕ} {X : c.Cut}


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
    c.Uncolored I (c.P.vert f).range :=
  .factor (still_proj hf hp) f.rank fun Z =>
    (c.full.specRank.len_map (spec_stable_realize Z) hf hp).2


variable (T : c.Tensor) (dI : Disjoint I c.l.mark.bits)

include T in
lemma still_recipe {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Still I (c.S.view c.slot Z) :=
  fun _ hg => (c.S.tie.stable_view_iff _ hz.fine.good (Op.rat_gate _)).mpr
    (hz.stable_gate (c.S.calibrated T.tensor) hg disjoint_compl_right)

include T dI in
lemma uncolored_recipe {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Uncolored I (c.S.view c.slot Z) := by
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

end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
