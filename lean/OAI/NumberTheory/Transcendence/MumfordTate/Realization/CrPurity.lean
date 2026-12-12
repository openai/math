module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysReduction
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrSpread
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCr
import OAI.NumberTheory.Transcendence.MumfordTate.G.CrWeights
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed

/-! # Spectral purity in geometric systems over ℚ -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups Deep Filter

variable [RealizationKit] [FrameRule.Reduction] [Geo.Mixed] [Spread.BasicFacts.{0}]
  {pp : PP} [SysFacts pp] {n : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n}

private lemma spectral (hc : pp.Crystalline) (hx : Geometric pp ⊥ X)
    {w} (hw : X.PureWeight RI.hod w) :
    X.CrPure pPhi w ∧ X.CrBoundedDeg pPhi := by
  obtain ⟨A,i,a,_,_,rfl,_,r,hr⟩ := hx.pure_source hw
  rw [RSys.base_refl] at hr
  have cp : (r.sys pp ⊥).CrPure pPhi i := by
    unfold RSys.CrPure
    filter_upwards [r.eventually_cr_charpoly hc] with p ⟨_,hf,h⟩ ι α
    rw [hf ι]
    simpa using h α
  have cd : (r.sys pp ⊥).CrBoundedDeg pPhi := by
    apply RSys.crBoundedDeg_of_charpoly
    filter_upwards [r.eventually_cr_charpoly hc] with p ⟨_,hf,_⟩ ι
    exact ⟨_,hf ι⟩
  exact ⟨(cp.tateTwist tateSys_crTate a).subquotient pPhi.validAt_bot hr,
    (cd.tateTwist tateSys_crTate.crBoundedDeg a).subquotient pPhi.validAt_bot hr⟩

theorem Geometric.crPure (hc : pp.Crystalline) (hx : Geometric pp ⊥ X)
    {w} (hw : X.PureWeight RI.hod w) :
    X.CrPure pPhi w :=
  (spectral hc hx hw).1

theorem Geometric.crBoundedDeg (hc : pp.Crystalline) (hx : Geometric pp ⊥ X) :
    X.CrBoundedDeg pPhi :=
  .of_pure hx.goodWeights.weights pPhi.validAt_bot fun _ _ _ h hw =>
    (spectral hc (.subquotient hx h) hw).2

end OAI.NumberTheory.Transcendence.MumfordTate
