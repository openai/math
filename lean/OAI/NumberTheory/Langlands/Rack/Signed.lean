module

public import OAI.NumberTheory.Langlands.Rack.NatTransfer
public import OAI.NumberTheory.Langlands.Rack.Mark
public import OAI.NumberTheory.Langlands.Rack.Side

/-!
# Signed expressions

Semantic positive and negative expressions in a joint family (cf. Paper 1
Theorem calculus:jensen). These are closed under a range of operations,
including tensors. When a maximal joint family and a compatible transfer
are chosen, positive expressions transfer to a point above the center
(negative: below). Marked families are signed both ways.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}
  {J : JensenTest Ω} {S : LMS C} {A : Row C}

structure Performs (T : NatTransfer J S) (s : Set Side) (x : Ω → S A) : Prop where
  bounded : HasBound x
  le (a) : a ∈ s → a.LE (x J.center) (T.map A x)

/--
Performs when tensored with any member of `m`. We use this twice
(tensor polar construction) to obtain a tensor-stable property.
-/
def polar (T : NatTransfer J S) (s : Set Side) (m : Gens S Ω) : Gens S Ω :=
  fun _ ↦ {x | HasBound x ∧ ∀ ⦃B⦄ ⦃y : Ω → S B⦄,
    y ∈ m B → Performs T s (fun t ↦ S.mul (x t) (y t))}

/-- Semantic positive (`s = .pos`) and negative (`s = .neg`) expressions. -/
def Signed (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) (s : Side)
    (x : Ω → S A) : Prop :=
  ∀ ⦃m⦄, g ≤ m → Maximal (Joint J S) m →
    ∀ T : NatTransfer J S, T.Sends m → x ∈ polar T {s} (polar T {s} m) A

end OAI.NumberTheory.Langlands.Rack
