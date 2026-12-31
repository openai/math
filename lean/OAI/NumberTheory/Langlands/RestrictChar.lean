module

public import OAI.NumberTheory.Langlands.FRep.RestrictBasic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Characters and determinants of restriction of scalars
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable (k : Type) {l : Type} {G : Type*} [Field k] [Field l] [Algebra k l]
  [FiniteDimensional k l] [Group G]

theorem trace_restrictScalars {V : Type*} [AddCommGroup V] [Module k V] [Module l V]
    [IsScalarTower k l V] [FiniteDimensional l V] (f : V →ₗ[l] V) :
    LinearMap.trace k V (f.restrictScalars k) =
      Algebra.trace k l (LinearMap.trace l V f) := by
  have := Module.Finite.trans (R := k) l V
  have rankOne (u : V →ₗ[l] l) (x : V) :
      LinearMap.trace k V ((u.smulRight x).restrictScalars k) =
      Algebra.trace k l (LinearMap.trace l V (u.smulRight x)) := by
    change LinearMap.trace k V ((LinearMap.toSpanSingleton l V x).restrictScalars k ∘ₗ
      u.restrictScalars k) = _
    rw [LinearMap.trace_comp_comm', LinearMap.trace_smulRight, Algebra.trace_apply]
    congr 1
    ext a
    exact (map_smul u a x).trans (mul_comm ..)
  let b := Module.finBasis l V
  let w i := ((b.coord i).comp f).smulRight (b i)
  have e : f = ∑ i, w i := LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]; exact (b.sum_repr (f x)).symm
  have ek : f.restrictScalars k = ∑ i, (w i).restrictScalars k := LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]; exact (b.sum_repr (f x)).symm
  rw [ek, e, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => rankOne ..)

namespace FRep

variable (X : FRep l G)

theorem char_restrictScalars (g : G) :
    (X.restrictScalars k).char g = Algebra.trace k l (X.char g) := by
  let := ResScalar.moduleOrig k l X
  have : FiniteDimensional l (ResScalar k l X) := X.finite
  let f : Module.End l (ResScalar k l X) := X.ρ g
  have e := trace_restrictScalars k f
  exact e

theorem det_restrictScalars (g : G) :
    (X.restrictScalars k).det g = Algebra.norm k (X.det g) := by
  let := ResScalar.moduleOrig k l X
  let f : Module.End l (ResScalar k l X) := X.ρ g
  have e := LinearMap.det_restrictScalars (R := k) (f := f)
  exact e

end FRep
end OAI.NumberTheory.Langlands
