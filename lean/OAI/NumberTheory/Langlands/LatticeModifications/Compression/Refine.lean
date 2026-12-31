module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Catalyst.Signal

/-! # Reading a marked digit inside a finer one -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [AddCommGroup B] {D D' : ALab finiteKit}

open Classical in
/-- Regard a marking J itself as catalyst, on ambient subgroup J. -/
def Mark.catalyst (J : Mark ι B D) : Catalyst ι B where
  C := D
  q x := if h : x ∈ J.J then J.digit ⟨x, h⟩ else 0

lemma Mark.catalyst_q (J : Mark ι B D) (x : G ι B) (h : x ∈ J.J) :
    J.catalyst.q x = J.digit ⟨x, h⟩ := dite_eq_left h

variable {H : Geo finiteKit}

/-- Precision change. Require one adapted coordinate presentation
with hot residue and cold extra bits. We also require
the reverse inclusion of period lattices (`J0`). -/
structure Refines (J' : Mark ι B D') (J : Mark ι B D) (T : ℝ)
    (x' : State H D'.lab) (x : State H D.lab) : Prop where
  le : J.J ≤ J'.J
  period : J'.J0 ≤ J.J0
  read : ∃ (R P : Lab finiteKit) (e : Lab.Gate D'.lab (R.prod (D.lab.prod P))),
    J'.catalyst.IsChart J e ∧ push e x' = anchor H R T ⊗ₑ x ⊗ₑ 0

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
