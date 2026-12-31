module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.ArithmeticData.Spec
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Height
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Bar
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Compound
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Final
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure

/-! G:split. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

open Real
open scoped Period.Canonical
open scoped Geo.Canonical

attribute [local instance] weilHeightFacts

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : ZpMatRep ℓ (AbsGal ℚ) ι)

/-- With de Rham and labels phrased on the extension of scalars
(i.e., in the headline theorem language). -/
theorem arithmeticData_geo (g : V.barRep.Geometric) (e : V.barRep.Effective) :
    ArithmeticData V := by
  obtain ⟨E,C,d,exc,f,c,pos,⟨A,b⟩,h⟩ :=
    (gather _ (lift_start V g e) interpolate).small
  refine ⟨E,C,d,exc,A,f,c,pos,b,fun p hp u n => ?_⟩
  have a : p ∈ (start V g e).good :=
    ⟨by rw [FinPlace.p_ratEquiv_symm]; exact hp, (unram_iff ..).mpr u⟩
  exact h p _ ⟨a,n,rfl⟩

/-- **Arithmetic data at good primes** (Paper 7, G:split, stronger).

A positive-dimensional integral ℓ-adic representation over ℚ,
continuous, unramified outside finitely many primes and de Rham with
nonnegative Hodge–Tate weights (expressed as Fil¹ = 0) at ℓ:
at every good prime, the charpoly of arithmetic Frobenius is defined
over a common number field in ℚ_[ℓ] with polylog coefficient heights.
Moreover one denominator works outside a set of finite total prime mass. -/
theorem arithmeticData
    (hc : Continuous V) (hr : V.qpRep.FinitelyRamified)
    (hdR : ∀ (v : FinPlace ℚ) (e : (resChar v.Comp).val = ℓ),
      (V.qpRep.loc v).DRAdmissible (pGal v.Comp ℓ e) ∧
      (V.qpRep.loc v).DdRFil (pGal v.Comp ℓ e) 1 = ⊥) :
    ArithmeticData V := by
  obtain ⟨g,e⟩ := bar V hc hr hdR
  exact arithmeticData_geo V g e

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
