module

public import OAI.NumberTheory.ShaFiniteness.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Tape.Supported

/-!
# Register recipes and their support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

variable {D : Script} {S : Square D} {t : Tape S}
    {f f' : D.R} {I I' : Set ℕ} {X Y : t.Cut}

namespace Auto

lemma rat (h : t.Auto I f) : f.Rat D.n := h.good.rat

lemma mono (h : t.Auto I f) (k : I ⊆ I') : t.Auto I' f :=
  ⟨h.good, h.supp.mono (fun _ hg => Gate.On.mono hg k), h.bij⟩

lemma pure (hf : f.Good D.n) (hp : f.Pure) (hb : Bijective (t.act f)) :
    t.Auto I f :=
  ⟨hf, Supported.mono hp (Set.singleton_subset_iff.mpr (Gate.on_one _)), hb⟩

variable [t.Register]

lemma of_pure (hf : f.Good D.n) (hp : f.Pure) (hu : IsUnit f) :
    t.Auto I f :=
  pure hf hp (t.specRank.bijective hf.rat hp hu)

lemma one : t.Auto I 1 := of_pure good_one pure_one isUnit_one

lemma gate {g : Gate} (hg : g.On I) : t.Auto I (Op.gate g) :=
  ⟨good_gate _, (supported_gate _).mono (Set.singleton_subset_iff.mpr hg),
    t.act_gate_bijective _⟩

lemma mul (h : t.Auto I f) (k : t.Auto I f') : t.Auto I (f*f') := by
  refine ⟨h.good.mul k.good, (h.supp.mul k.supp).mono ?_, ?_⟩
  · rintro _ ⟨_,hg,_,hg',rfl⟩
    exact Gate.On.mul hg hg'
  · rw [t.act_mul h.rat k.rat]
    exact h.bij.comp k.bij

end Auto

variable [FlagTheory.{1}] {m : Meter (F t.Cut)} {x : F t.Cut}

lemma basis_recipe (m : Meter (F t.Cut)) (I : Set ℕ) :
    IsBasisLattice {X | t.Recipe m I X} where
  bot_mem := Recipe.bot
  top_mem := Recipe.top
  supClosed _ h _ k := Recipe.sup h k
  infClosed _ h _ k := Recipe.inf h k

lemma Recipe.mono (h : t.Recipe m I X) (k : I ⊆ I') : t.Recipe m I' X := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | ray hz r => exact .ray (hz.mono k) r
  | proj hf hp hi => exact .proj hf hp hi
  | map hf _ ih => exact .map (hf.mono k) ih
  | sup _ _ h₁ h₂ => exact .sup h₁ h₂
  | inf _ _ h₁ h₂ => exact .inf h₁ h₂

lemma Recipe.ch (h : m.Ch I x) (r : ℝ) : t.Recipe m I (cut x r) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact .ray hz r

variable [t.Valid] (hm : t.Calibrated m)
include hm

namespace Calibrated

lemma act (g : Gate) (x : F t.Cut) : m.act g x = warp (t.act (gate g)) x := by
  apply cut_ext; intro r
  rw [cut_warp (t.act_gate_bijective _), Meter.act, cut_gateAct, hm.action]
  rfl

lemma cut_act (g : Gate) (x : F t.Cut) (r : ℝ) :
    cut (m.act g x) r = (t.act (gate g)).map (cut x r) := by
  rw [hm.act, cut_warp (t.act_gate_bijective _)]

lemma stable_gate_of_act {g : Gate} (h : m.act g x = x) (r) :
    t.Stable (gate g) (cut x r) := by
  rw [Stable, ← hm.cut_act, h]

lemma cheap_eval (z : Chamber) (r) : t.Cheap (cut (m.eval z) r) := by
  rw [Meter.eval, hm.cut_act]
  exact (hm.cheap ..).motion _

lemma inv_eval (z : Chamber) (r) : t.Sp (cut (m.eval z) r) := by
  rw [Meter.eval, hm.cut_act]
  exact (hm.inv ..).motion _

lemma cheap_ch (hx : m.Ch I x) (r) : t.Cheap (cut x r) := by
  obtain ⟨z,_,rfl⟩ := hx
  exact hm.cheap_eval ..

lemma inv_ch (hx : m.Ch I x) (r) : t.Sp (cut x r) := by
  obtain ⟨z,_,rfl⟩ := hx
  exact hm.inv_eval ..

lemma stable_ch (hx : m.Ch I x) (hf : f.Rat D.n)
    (hs : f.Supported {g | g.On I'}) (d : Disjoint I I') (r) :
    t.Stable f (cut x r) :=
  (hm.inv_ch hx r).stable_of_supported hf hs fun _ hg =>
    hm.stable_gate_of_act (hx.fixed hg d.symm) r

lemma warp_ch (hx : m.Ch I x) (hf : t.Auto I' f) (d : Disjoint I I') :
    warp (t.act f) x = x := warp_eq (hm.stable_ch hx hf.rat hf.supp d)

end Calibrated

lemma Recipe.small (h : t.Recipe m I X) : t.Small X := by
  induction h with
  | bot => exact t.small_bot
  | top => exact t.small_top
  | ray => exact (hm.cheap_eval ..).small
  | proj hf _ _ => rw [← Hom.map_top]; exact t.small_top.map hf
  | map hf _ ih => exact ih.map hf.good
  | sup _ _ h₁ h₂ => exact h₁.sup h₂
  | inf _ _ h₁ h₂ => exact h₁.inf h₂

lemma Recipe.stable_gate (h : t.Recipe m I X) {g : Gate}
    (hg : g.On I') (d : Disjoint I I') : t.Stable (gate g) X := by
  induction h with
  | bot => exact t.stable_bot _
  | top => exact t.stable_top _
  | ray hz r =>
    exact hm.stable_gate_of_act (m.act_eval_disjoint hg hz d.symm) r
  | proj hf hp _ =>
    rw [← Hom.map_top]
    exact Hom.Stable.top.map (t.act_commute hf.rat (rat_gate _) (hp.commute g)).symm.eq
  | map hf _ ih =>
    exact ih.hom.map (t.act_commute hf.rat (rat_gate _)
      (hf.supp.commute_gate hf.rat.supp (fun _ h => Gate.On.commute h hg d))).symm.eq
  | sup _ _ h₁ h₂ => exact h₁.sup h₂
  | inf _ _ h₁ h₂ => exact h₁.inf h₂

end OAI.NumberTheory.ShaFiniteness.Tape
