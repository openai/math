module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Subspace
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! # A model of the associated vector sheaf -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {X : Display k}

/-- Sheafification via representatives. -/
structure Associate (F : VP X) where
  dst : VP X
  sheaf : Presheaf.IsSheaf X.J dst
  rep (Y) : VAt F Y →ₗ[ℝ] VAt dst Y
  res {Y Z} (f : Z ⟶ Y) (x) : resm dst f (rep Y x) = rep Z (resm F f x)
  eq_iff {Y x y} : rep Y x = rep Y y ↔ Locally Y fun _ f => resm F f x = resm F f y
  loc {Y} (z) : Locally Y fun Z f => ∃ x, rep Z x = resm dst f z

/-- Model of sheafification. -/
@[no_expose] noncomputable def associate (F : VP X) : Associate F where
  dst := sheafify X.J F
  sheaf := sheafy_module F
  rep := ηm F
  res := resm_ηm
  eq_iff := ηm_eq_iff
  loc := locally_ηm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
