module

public import OAI.NumberTheory.Langlands.OC.Wire

/-!
# Incarnation of matrix circuits

Part of Paper 1 Measurements §§40–44. Use a category with directed prices.
Interface giving realization of coordinate-scale matrix circuits on the nose,
including preservation of eventually-equal matrices. This layer doesn't
involve prices. Uses `Wire` for strict tensoriality. The admissibility predicate
for maps is supplied as a parameter; use equal-grade matrices satisfying
bounds of choice (globally budgeted, or locally exponent-bounded).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open Filter

/-- Realization of based spaces and matrices in a tensor category. -/
structure Incarnation (s : Scale) (C : Ac.{0}) [Tensor C] (R : Type) where
  atom : Space s → C
  map (A B : Wire s) : Mat A.space B.space R → Mor (A.obj atom) (B.obj atom)

variable {s : Scale} {C : Ac.{0}} [Tensor C] {R : Type} (I : Incarnation s C R)

abbrev Incarnation.obj (A : Wire s) := A.obj I.atom

variable [Semiring R]

structure Incarnation.Law
    (adm : ∀ {X Y : Space s}, Mat X Y R → Prop) : Prop where
  congr {A B M N} : adm M → (∀ᶠ i in s.U, M i = N i) → I.map A B M = I.map A B N
  id (A) : I.map A A (.id _) = aid _
  seq {A B D M N} : adm M → adm N →
    I.map A D (M.seq N) = I.map A B M ≫ₐ I.map B D N
  add {A B M N} : adm M → adm N →
    I.map A B (M + N) = I.map A B M + I.map A B N

  tensor {A B A' B' M N} : adm M → adm N →
    I.map (.pair A A') (.pair B B') (M.tensor N) = I.map A B M ⊗ₐ I.map A' B' N
  braid (A B) : I.map (.pair A B) (.pair B A) (.braid _ _) =
    (tBraid (I.obj A) (I.obj B)).hom
  assoc (A B D) : I.map (.pair (.pair A B) D) (.pair A (.pair B D)) (.assoc _ _ _) =
    (tAssoc (I.obj A) (I.obj B) (I.obj D)).hom
  lUnit (A) : I.map (.pair .one A) A (.lUnit _) = (tLUnit (I.obj A)).hom
  rUnit (A) : I.map (.pair A .one) A (.rUnit _) = (tRUnit (I.obj A)).hom

end OAI.NumberTheory.Langlands.OC
