module

public import OAI.NumberTheory.Langlands.FlowLine
public import OAI.NumberTheory.Langlands.UnitaryCore
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.TimeRep
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# The readout is the arithmetic Satake multiset
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {η : ClosureHom ℚ F}
  [Stabilizers K] [FullLocal K] [FullLocalBasic K]

/-- Companion of `Reading.satake` with arithmetic Frobenius sign.
Local factors in arithmetic convention: see `Param.eulerRoots_dual_formula`. -/
theorem radio_local (X : HilbRep (ZF K η)) [FiniteDimensional ℂ X] (hu : X.Unitary)
    (v : FinPlace F) (hg : goodAt K η v {k | X.ρ (1, k) = 1})
    {z} (hz : z ∈ frobs K η v) (P : Prolong K η v) :
    let L := (X.parameter hu).toParam.comp P.locFin
    L.rep.Iso (X.flowRep.comp P.locFin.toMonoidHom) ∧
      L.Unramified ∧ L.dual.eulerRoots = (X.ρ z).toLinearMap.charpoly.roots := by
  let A := (X.parameter hu).toParam
  have w : A.rep.Iso X.flowRep :=
    (X.parameter hu).rep_toParam.trans (X.parameter_iso hu)
  -- As in ReadingLocal
  have g : A.GoodAt v := by
    obtain ⟨e⟩ := w
    intro x hx k hk
    apply LinearMap.ext
    intro y
    apply e.injective
    refine (e.isIntertwining _ _ _ _).trans ?_
    change X.ρ (1, k) (e y) = e y
    rw [show X.ρ (1, k) = 1 from hg x hx k hk]; rfl
  have u := (A.unramified_locFin P).mpr g
  exact ⟨(A.rep_comp _).trans (w.comp _), u, by
    change (A.comp P.locFin).dual.eulerRoots = _
    rw [u.dual.eulerRoots_frob, Param.roots_dual, ← g.roots_inv_eq_locFin _ hz,
      ← Param.roots_inv, inv_inv]
    exact congrFun w.roots z⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
