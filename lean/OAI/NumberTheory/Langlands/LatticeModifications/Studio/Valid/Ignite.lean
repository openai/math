module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelAPI
public import OAI.NumberTheory.Langlands.DG.Mist
public import OAI.NumberTheory.Langlands.ModuleSlide
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.DG.PlayRestrict
import OAI.NumberTheory.Langlands.Calibration.Color
import OAI.NumberTheory.Langlands.DG.ProbeLittle

/-! # Ignition at a venue via tester evaluation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid
open Calibration DG Probe

variable {ι : Type} {L : Lab ι} {U : Studio ι} {b : ℕ}
  [CanvasLaw]
  {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [PanelLitAPI A] [Law.Calc]
  (v : U.Valid L b)
  {Y : Mint U.heart} (y : Y.Good 1)

include v y

set_option backward.isDefEq.lazyProjDelta false
attribute [local irreducible] Play.post
lemma ignite {m : Seal.Mode} {s : ActionA ((U.stage L).sec m).C.triCat.ac A}
    (p : Play Y.metal.C A) (l : Lit p.action Y.metal.price)
    (c : ∃ f : Mist, f.Cloudy p.obj)
    (e : s.Slide (p.post U.test.T.bar).action (acFunctor (U.look Y L m).h))
    {w} (hw : w ∈ L.tube) : Lit s (((U.stage L).sec m).P.price w) := by
  obtain ⟨f,h⟩ := c
  obtain ⟨σ,_,d,t,P,k,-⟩ := v.plank
  obtain ⟨z,hz,rfl⟩ := k hw
  let Q : {q : Price Y.metal.C.triCat // q.Complete} := ⟨_,y.metal.complete⟩
  have r := PanelLitAPI.panels p (model d Q).toView y.metal.integral Q.2 l
    (f.regular_post p h (probe_little d)) hz
  have a := P.display v.rich Q hz (v.inside hw) (h := (v.priced y).feasible)
  have m₁ := (p.tight_pull _ P.arm.barMap).modData
  have b₁ : (p.post U.test.T.bar).action.Slide (p.post (shape ℚ d)).action a.exact.af :=
    ⟨⟨m₁.move,m₁.natural⟩⟩
  exact (r.pull a b₁).pull (DMap.shows_one.mp ((v.look m y).shows hw)) e

end OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid
