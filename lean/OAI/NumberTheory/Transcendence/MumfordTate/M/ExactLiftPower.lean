module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLiftDual
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactThrough

/-!
# Power pullback
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site Deep

local notation "ih" => algebraMap ℤ ZHat

variable {B : L.Base} {pp : PP}
  {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {J : Journey B m} {J' : Journey B n}
  {A : Lift B m} {D : Lift B n}

namespace Power

variable [EtaleAnFacts] {C : L.Base} {k : ℕ} (h : Power B C k)

def pullLift (A : Lift C n) : Lift B n where
  rho := A.rho.comp h.loopMap
  fiber K _ r hx := A.fiber K (h.route r) (h.route_mem r hx)

lemma valid {A : Lift C n} {J : Journey C n} (a : A.Valid pp J) :
    (h.pullLift A).Valid pp (h.pull J) := by
  refine ⟨a.cont.comp h.continuous_loopMap, ?_, fun _ _ _ _ => a.geo ..,
    fun _ _ _ _ => a.period .., ?_⟩
  · intro p
    change (A.rho (h.loopMap _)).val = _
    rw [h.loopMap_arch]
    exact a.arch _
  · intro K _ r hx σ ℓ
    change _ = GeneralLinearGroup.map _ (A.rho (h.loopMap _))
    rw [h.loopMap_return]
    exact a.gal ..

end Power

theorem Fort.FromCell.origin [RealizationKit] [Native]
    {D : Fort B} {A} (f : D.FromCell pp A) :
    D.TrueOrigin pp (D.h.pullLift A.dual) :=
  ⟨f.ok.travels, f.ok.runs, D.h.valid (f.valid.dual D.S.P.mon (fun _ => rfl)),
    A, f, ⟨D.h.canonical,fun _ => rfl⟩, fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
