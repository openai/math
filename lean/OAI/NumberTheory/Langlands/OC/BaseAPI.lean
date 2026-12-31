module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# Ordinary bases (interface)
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections

class BaseAPI : Prop where
  regular {B : Base} : B.Ordinary → B.Regular
  designate {s : Scale} {R : Arith} {d : Data s R} (h : d.Full) :
    ∃ p c, ∃ r : Realization s ⟨R,p,c⟩, r.toData = d
  many {s : Scale} {R : Arith} {d : Data s R} {F : LField} (h : d.Good F) :
    ∃ v : ℕ → R.Place, Pairwise fun i j ↦ (v i).Coprime (v j)

end OAI.NumberTheory.Langlands.OC
