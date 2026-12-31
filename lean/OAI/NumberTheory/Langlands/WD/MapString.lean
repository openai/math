module

public import OAI.NumberTheory.Langlands.WD.String
public import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.RepresentationTheory.Langlands.LinearBC.Linear

/-!
# Scalar extension of strings
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

open RepresentationTheory.Langlands

open WeilDegree

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]

theorem map_string (σ : k →+* l) (X : FRep k W) (h : X.OpenKer) (m : ℕ) :
    ((string X h m).map σ).Iso (string (X.map σ) (h.map σ) m) := by
  let := σ.toAlgebra
  let D := string X h m
  let E := string (X.map σ) (h.map σ) m
  let e : (D.map σ) ≃ₗ[l] E := LinearBC.piEquiv k l (fun _ => X.V)
  let f := e.toLinearMap.comp (D.toMap σ)
  have hf (x : D) (i) : f x i = X.toMap σ (x i) :=
    congrFun (LinearBC.piEquiv_tmul l 1 x) i
  refine iso_map_of_isBC f (fun g x => ?_) (fun x => ?_)
    ((IsBC.equiv e).comp (D.isBC_toMap σ))
  · funext i
    rw [hf]
    change X.toMap σ ((X.tateWeil (i : ℕ)).ρ g (x i)) =
      ((X.map σ).tateWeil (i : ℕ)).ρ g (f x i)
    rw [FRep.tateWeil_apply, FRep.tateWeil_apply, hf, map_smulₛₗ, FRep.ρ_toMap,
      map_zpow₀, map_zpow₀, map_natCast]
  · funext i
    rw [hf]
    cases i using Fin.cases with
    | zero => exact map_zero (X.toMap σ)
    | succ i => exact (hf x i.castSucc).symm

end OAI.NumberTheory.Langlands.WD
