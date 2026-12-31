module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.DegreeOne

/-!
Analytic upper bound for a norm index (interface for CFT).

An open subgroup of the idele class group which, for almost all absolute
degree one places of L, contains the local component group at the restriction,
has index ≤ [L:K] (statement uses the Nat index, so need not assume finite index).
-/

public section

namespace OAI.NumberTheory.Langlands.PNT

class IndexBound : Prop where
  upper (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (U : Subgroup (IdeleClass K)) (hU : IsOpen (U : Set (IdeleClass K)))
    (h : ∀ᶠ w : FinPlace L in degreeOne L, ∀ x,
      IdeleClass.single (w.restrict (algebraMap K L)).toPlace x ∈ U) :
    U.index ≤ Module.finrank K L

end OAI.NumberTheory.Langlands.PNT
