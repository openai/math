module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Finite expressions over axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {S T R : WireSys C} {I J : Type} {X : C}

/-- Expressions with predicate constants, grouped by axis. -/
inductive Recipe (S : WireSys C) (J : Type) : C → Type
  | input {X : C} (j : J) (p : S.pred X) : Recipe S J X
  | bot {X : C} : Recipe S J X
  | top {X : C} : Recipe S J X
  | inf {X : C} (p q : Recipe S J X) : Recipe S J X
  | sup {X : C} (p q : Recipe S J X) : Recipe S J X
  | map {X Y : C} (f : Mor X Y) (p : Recipe S J X) : Recipe S J Y
  | pre {X Y : C} (f : Mor X Y) (q : Recipe S J Y) : Recipe S J X
  | cyl {X : C} (Y : C) (p : Recipe S J X) : Recipe S J (X ⊗ₒ Y)

namespace Recipe

/-- Evaluate after assigning an embedding at each axis. -/
def eval (v : J → S.Emb T) : {X : C} → Recipe S J X → T.pred X
  | _, input j p => v j p
  | _, bot => ⊥
  | _, top => ⊤
  | _, inf p q => p.eval v ⊓ q.eval v
  | _, sup p q => p.eval v ⊔ q.eval v
  | _, map f p => T.map f (p.eval v)
  | _, pre f q => T.pre f (q.eval v)
  | _, cyl y p => T.ten.cyl y (p.eval v)

theorem emb (t : Recipe S J X) {v : J → S.Emb T} {w : J → S.Emb R}
    {g : T.Emb R} (h : ∀ j {Y} (p : S.pred Y), g (v j p) = w j p) :
    g (t.eval v) = t.eval w := by
  induction t <;> simp [eval, *]

theorem emb_ul (t : Recipe S J X) {U : UFrame I} {R : I → WireSys C} {P : WireSys C}
    (Q : UL U R P) (v : J → S.Emb T) (w : (i : I) → J → S.Emb (R i))
    (g : T.Emb P)
    (h : ∀ j {Y} (p : S.pred Y), g (v j p) = Q.cls (fun i => w i j p)) :
    g (t.eval v) = Q.cls fun i => t.eval (w i) := by
  induction t <;> simp [eval, *]

end Recipe
end OAI.NumberTheory.Langlands.WireSys
