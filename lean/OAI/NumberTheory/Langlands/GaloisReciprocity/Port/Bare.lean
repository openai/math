module

public import OAI.NumberTheory.Langlands.SurfacePort

/-!
# The bare port (singleton alphabet)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Port

/-- Unique port from the singleton alphabet. -/
def bare (A : Alphabet) : Port finiteKit.unit A where
  get _ := ()
  put a _ := a
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

variable {A B : Alphabet}

theorem eq_bare (p : Port finiteKit.unit A) : p = bare A :=
  Port.ext fun a _ => p.put_get a

theorem bare_trans (p : Port A B) : (bare A).trans p = bare B :=
  eq_bare _

theorem bare_unit : bare finiteKit.unit = .refl _ :=
  (eq_bare _).symm

theorem apart_bare (p : Port A B) : p.Apart (bare B) :=
  fun _ _ _ => rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Port
