module

public import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link.LinkedTriv
import OAI.NumberTheory.Langlands.OC.Splitting
import OAI.NumberTheory.Langlands.OC.PrimeBudget
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.Links
import OAI.NumberTheory.Langlands.BoxBoundClosure
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.Base.Scalar

/-!
Global: closure
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

theorem pathAPI : PathAPI := by
  let := boxBound
  let := baseAPI
  exact {
    away := fun r _ _ _ hm hv => awayHere r hm hv
    split := splitHere
    split_below := splitBelow
    split_of_coeff := splitPrime
    calibration := fun r _ v _ _ _ _ hb _ _ hd =>
      ((r.good _).budget hb).calibrate (splitHere r _ v) hd
    prime := by
      intro s B r p h hh
      obtain ⟨m, hb, eq⟩ := prime_budget s p h hh
      exact ⟨⟨_,hb⟩, ((r.good _).budget (A := .one) (B := .one) hb).calibrate
        (splitHere r _ (.finite (botPrime p))) (by rw [eq, zero_sub])⟩
    scalar_one := Base.Ordinary.one_scalar
    scalar_mul := Base.Ordinary.mul_scalar
    scalar_add := Base.Ordinary.add_scalar
    link := links
    central := by
      intro B h F v
      obtain ⟨w,ne⟩ := exists_ne v
      obtain ⟨l⟩ := links h v w
      let := BaseAPI.regular h
      exact ⟨l.central (Base.Regular.coprime F ne.symm)⟩
  }

end OAI.NumberTheory.Langlands.OC
