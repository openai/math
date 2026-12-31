module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Van
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# Daybreak and wharf solvency on the pair face
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open PIT Emission

variable {I : Type}

structure Cab.Awake {M : Machine I} (r : Cab M P) : Prop where
  early : ∃ l, Daybreak r.U r.kit P.F l
  basic {j : Job M} : j.Valid r.U → (j.wharf r.wheel).Basic
  mask : r.bare.mask = r.paid.mask

variable {C : Ac.{0}} [Tensor C] {T : Theme I} {x : Years C T}

lemma Van.awake {U m wide} (v : Van (x := x) U m wide P)
    {p s d} (a : x.Age U p s d P.F m) : v.cab.Awake where
  early := ⟨_,a.decks.daybreak⟩
  basic h := ⟨a.decks.wellStocked,a.basic.guard,h.bank,h.roles,h.exterior_bank,h.exterior_roles⟩
  mask := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
