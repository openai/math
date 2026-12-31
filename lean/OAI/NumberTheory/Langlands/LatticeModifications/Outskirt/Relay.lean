module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-! Insertion hedge: transport wages through ONE horizontal enlargement. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M M' : Machine I} {p : Lamps M} {p' : Lamps M'}

abbrev Cash (M : Machine I) := ∀ i D, EntryCoin M i D

abbrev Maps (p : Lamps M) (p' : Lamps M') :=
  ∀ i A, (p i).Cut (M.V i A) → (p' i).Cut (M'.V i A)

/-- Admissible at: D a difference, plain steps; u & v gauges. -/
structure Works (u : Cash M) (v : Cash M') (g : Maps p p')
    (P : Plate p) (P' : Plate p') (i : I) (K : Kit) : Prop where
  cost {A} : A ⊆ K.tokens → A.Plain → ∀ a b,
    (p' i).ν ((g i A a).defect (g i A b)) = (p i).ν (a.defect b)
  plate {A} : A ⊆ K.tokens → A.Plain →
    g i A (P.cut i A) = P'.cut i A
  mint {D} : D ⊆ K.tokens → D.Steps → Mint M i D (u i D) ∧ Mint M' i D (v i D)
  push {A D C} : Disjoint A D → A ∪ D = C → C ⊆ K.tokens → C.Plain → D.Steps →
    ∀ a, g i C (((p i).eye.map (put M i A D C (u i D))).push a) =
      ((p' i).eye.map (put M' i A D C (v i D))).push (g i A a)

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
