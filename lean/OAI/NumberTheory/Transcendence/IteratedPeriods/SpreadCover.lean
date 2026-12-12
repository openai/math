module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
public import OAI.Topology.UniversalCover
import OAI.Topology.ChartRestriction
import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadJacobian
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpreadExistence

/-!
# Universal cover of a marked spread
A standard smooth presentation gives complex local charts of the spread's locus.
The universal cover is based at its marked generic point.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

open OAI.Topology

variable (W : MarkedSpread)

instance : ConnectedSpace W.locus :=
  isConnected_iff_connectedSpace.mp (MarkedSpreadSupply.holds.connected W)

open Filter MvPolynomial
open scoped ContDiff

instance : StronglyLocallyContractibleSpace W.locus := by
  classical
  let f := fun y : W.ι → ℂ =>
    (fun k : W.Free => y k.val, fun i => aeval y (W.equations i))
  have hf : ContDiff ℂ ω f :=
    (contDiff_pi.mpr fun k => contDiff_apply _ _ _).prodMk
      (contDiff_pi.mpr fun i => PolyImplicit.contDiff_aeval _)
  refine stronglyLocallyContractibleSpace_of_charts.{0} fun x => ⟨W.Free → ℂ, _, Analytic.CManifold.slc _, ?_⟩
  let L := (LinearEquiv.ofBijective (fderiv ℂ f x.val).toLinearMap
    (W.bijective_fderiv_chartMap x.property)).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f L.toContinuousLinearMap x.val :=
    (hf.analyticOnNhd x.val (Set.mem_univ _)).hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph f
  obtain ⟨g, hg, -⟩ := exists_subtype_chart_of_locally_split (x := x) (i := fun z => (z, 0))
    e continuous_fst (continuous_id'.prodMk continuous_const)
    (fun _ => rfl) hd.mem_toOpenPartialHomeomorph_source
    (Eventually.of_forall fun a => by
      change a ∈ _ ↔ f a = ((f a).1, 0)
      simp only [W.mem_locus, f, Prod.mk.injEq, true_and]
      exact funext_iff.symm)
  exact ⟨g, hg⟩

instance : PathConnectedSpace W.locus := .of_locallyPathConnectedSpace

private def chosen : UniversalCover (⟨W.generic, W.generic_mem⟩ : W.locus) :=
  (exists_universalCover _).some

def Cover : Type := W.chosen.Cover

@[no_expose] instance : TopologicalSpace W.Cover := W.chosen.top

instance : SimplyConnectedSpace W.Cover := W.chosen.simply

def π : C(W.Cover, W.locus) := W.chosen.proj

def origin : W.Cover := W.chosen.origin

@[simp] theorem π_origin : W.π W.origin = ⟨W.generic, W.generic_mem⟩ :=
  W.chosen.proj_origin

theorem isCoveringMap : IsCoveringMap W.π := W.chosen.covering

theorem surjective : Function.Surjective W.π := W.chosen.surjective

instance : StronglyLocallyContractibleSpace W.Cover :=
  stronglyLocallyContractibleSpace_of_charts.{0} fun x =>
    let ⟨e, h, _⟩ := W.isCoveringMap.isLocalHomeomorph x
    ⟨_, _, inferInstance, e, h⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
