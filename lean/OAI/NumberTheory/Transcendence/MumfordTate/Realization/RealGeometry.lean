module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrPurity
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Comparing
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBasic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCr
import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrClosed
import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Closed

/-! # Full geometric input for the comparison theorem -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups Deep Arith.Local Filter

section

variable [RealizationKit] {pp : PP}
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

theorem Geometric.isDeRham [pp.Spec] (hx : Geometric pp K X) :
    X.IsDeRham := by
  refine RSys.Pred.generate_le ?_ RSys.IsDeRham.tensorClosed _ _ _ _ hx
  rintro _ _ _ _ ⟨X,i,r,rfl⟩
  exact r.sys_isDeRham pp .rat .rat

variable [SysFacts pp] [Spread.BasicFacts.{0}] [FrameRule.Reduction]

private lemma inverse (hc : pp.Crystalline) (hx : Geometric pp K X) :
    ∀ᶠ p in cofinite, ∀ ι, X.InverseCrystalline p ι := by
  obtain ⟨A,i,a,hA,_,r,hr⟩ := hx.proper_source
  filter_upwards [r.eventually_inverseCrystalline hc hA,
    eventually_localField_le_unram K] with p hp hu ι
  have hx' : (r.sys pp K).InverseCrystalline p ι := hp ι
  exact (hx'.tateTwist ((RSys.crystalline_base _ _ _ bot_le).mpr
    (tateSys_crystalline p ι)) a).subquotient (hu ι) hr

theorem Geometric.crystalline (hc : pp.Crystalline) (hx : Geometric pp K X) :
    ∀ᶠ p in cofinite, ∀ ι, X.Crystalline p ι := by
  filter_upwards [inverse hc hx, inverse hc (.dual hx)] with p hp hp' ι
  rw [RSys.crystalline_iff_inverse]
  exact ⟨hp ι,hp' ι⟩

end

@[expose] def RealGeometryTheorem : Prop :=
  ∀ (pp : PP) [pp.Spec], pp.Crystalline → pp.RealGeometry

theorem RealGeometryTheorem.assemblyStep [SysTheory] [Spread.BasicFacts.{0}]
    [FrameRule.Reduction] [Geo.Mixed] [HodgePolar] :
    RealGeometryTheorem := fun pp _ hc => ⟨{
  toBasic := geometric_basic pp
  etTate := tateSys_etTate
  crTate := tateSys_crTate
  crPure _ hx _ := Geometric.crPure hc hx
  crBoundedDeg _ hx := Geometric.crBoundedDeg hc hx
  tateSquare := tateSys_tateSquare
  deRham _ := Geometric.isDeRham
  crystalline _ := Geometric.crystalline hc
}⟩

end OAI.NumberTheory.Transcendence.MumfordTate
