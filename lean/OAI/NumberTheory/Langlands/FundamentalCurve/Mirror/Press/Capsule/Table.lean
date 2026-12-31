module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Slot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.CapLimit
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# The capsule layout at a record

`Bin` is the record fiber; `rootsIn` indexes the original sectors
needed at this record. `stock` is the passive pot to tensor on (all
slot layer outcomes), `rates` its lease, `folds` the iso passing
between a tensor of amplified factors and an amplified pot. `table`
is just the grading whose cut is used in BPencil at this layout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open scoped Ac
open Recording

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]
variable {σ : Type} [Fintype σ]
variable (u : Capsule τ N) (f : TFun N C) (X : σ → C) (p : σ → Equiv.Perm J)

abbrev Bin (z : Both J) := Record.Fiber (Both.label p) z

abbrev table :=
  Record.layers X p (u.board f J) (Both.label p)

variable (z : Both J)

abbrev rootsIn (a : Bin p z) := X a.1.1

abbrev stock (a : Bin p z) := u.pot a.1.2

abbrev folds (a : Bin p z) := u.fold f a.1.2

abbrev rates (a : Bin p z) := u.rate (p a.1.1) a.1.2

variable [Abel C]

abbrev cut (U : Sb (bipro X)) := (u.table f X p).cut z (U.tensor ⊤)

variable [Measured C] [LengthComplete C] [DecidableEq J]

/-- A β quotation at a record (for one axis). -/
abbrev Quote (U : Sb (bipro X)) (j : J ⊕ J) (β : EReal) :=
  CapLimit f.toAF (rootsIn X p z) (u.folds f p z) (u.rates p z)
    (u.cut f X p z U) (Pi.single j 1) β

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
