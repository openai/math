module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Transport
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Branch

/-!
# Add packets, enlarge the field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems ArithmeticOrbits

variable {I J : Type} {Z : Hall} {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]

def Leaf.change (L : Leaf I) (f : J → I) : Leaf J where
  D := L.D
  P := fun j => L.P (f j)
  δ := L.δ
  pos := L.pos
  mass := fun _ => L.mass _

def Branch.change (B : Branch Z I) (f : J → I) : Branch Z J where
  leaf := B.leaf.change f
  le := B.le
  pt := B.pt
  mem := B.mem
  fixes _ _ h := B.fixes (i := f _) h

variable (d : Dispatch)

/-- Take all lifts of packets. -/
def Leaf.extend (L : Leaf I) (h : L.D ≤ F) : Leaf I where
  D := F
  P i := {τ | τ.comp (IntermediateField.inclusion h).toRingHom ∈ L.P i}
  δ := L.δ
  pos := L.pos
  mass i := (L.mass i).trans_eq (d.mass h (L.P i)).symm

lemma Leaf.extend_has (L : Leaf I) (h : L.D ≤ F) (i σ) :
    (L.extend d h).Has i σ ↔ L.Has i σ := .rfl

def Branch.extend (B : Branch Z I) (h : B.leaf.D ≤ F) : Branch Z I where
  leaf := B.leaf.extend d h
  le := B.le.trans h
  pt := B.pt
  mem a := h (B.mem a)
  fixes _ _ g := B.fixes ((B.leaf.extend_has d h _ _).mp g)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
