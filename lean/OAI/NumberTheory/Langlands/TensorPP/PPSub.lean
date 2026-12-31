module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic

/-!
# Cylinders on subsystems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP

open RawPP RawPP.Closed

variable {C : Ac} [Tensor C] {P : RawPP C}

/-- Tensor structure on a subsystem closed under cylinder. -/
def sub (T : TensorPP P) (U : P.Closed)
    (h : ∀ Y {X} {p : P.pred X}, U.mem p → U.mem (T.cyl Y p)) :
    TensorPP U.raw where
  cyl Y _ p := ⟨_, h Y p.property⟩
  cyl_top Y := Cut.ext (T.cyl_top Y)
  cyl_bot Y := Cut.ext (T.cyl_bot Y)
  cyl_sup Y _ p q := Cut.ext (T.cyl_sup Y p.val q.val)
  cyl_inf Y _ p q := Cut.ext (T.cyl_inf Y p.val q.val)
  cyl_map Y _ _ f p := Cut.ext (T.cyl_map Y f p.val)
  cyl_pre Y _ _ f p := Cut.ext (T.cyl_pre Y f p.val)
  cyl_nat g p := T.cyl_nat g p.val
  cyl_assoc p Y Z := Cut.ext (T.cyl_assoc p.val Y Z)
  cyl_unit p := Cut.ext (T.cyl_unit p.val)

end OAI.NumberTheory.Langlands.TensorPP
