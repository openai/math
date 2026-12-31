module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.InspectCoin
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bureau

/-! # Bureau service via a vivid exhibit -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Through-composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

namespace Exhibit

variable [RoofLaw] {σ : Type} [Fintype σ] {d : σ → ℕ} {dsp : Exhibit w c Y d}


variable [WhAPI] (z : ∀ᶠ u in atTop, dsp.slot u)

include z

lemma bright (h : Carve U b s c F m w P f) :
    Bright dsp.lamp f := by
  filter_upwards [z,dsp.checked h] with u tu e
  exact (e tu).green

lemma bureau (v : Vivid dsp.lamp) :
    Bureau x U b s c F m w where
  leads h j pq := by
    refine v.leads (bright z h).source (bright z j) ?_
    filter_upwards [z,dsp.checked h,dsp.checked j,dsp.wide.eventually pq] with u z h j e
    exact (h z).leads (j z) e
  same h j eq := by
    refine v.same (bright z j) ?_
    filter_upwards [z,dsp.checked h,dsp.checked j,
      dsp.wide.eventually eq.1,dsp.wide.eventually eq.2] with u z h j e e'
    exact (h z).same (j z) e e'
  top h top := by
    refine v.iso (bright z h).source (bright z h).target _ ?_
    filter_upwards [z,dsp.checked h,dsp.wide.eventually top] with u z h t
    exact (h z).iso t
  dock h j k eq disj := by
    refine v.dock (bright z h).source (bright z j) (bright z k) ?_
    filter_upwards [z,dsp.checked h,dsp.checked j,dsp.checked k,
      dsp.wide.eventually eq.1,dsp.wide.eventually eq.2,dsp.wide.eventually disj] with u z h j k e e' d
    exact (h z).dock (j z) (k z) e e' d

end Exhibit

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
