module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# One-active estimates, API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}

open Link
open scoped BigOperators

/-- Add probe noise then move. -/
structure Shot (A Z : Reg R) where
  b : BS Z
  act : Link (A ⊗ᵣ Z) (A ⊗ᵣ Z)

namespace Shot

variable {Z : Reg R} (g : Shot A Z)

def view (F : BS A) := (F ⊗ₛ g.b).mv g.act

def see (F : BS (B ⊗ᵣ A)) : BS (B ⊗ᵣ A ⊗ᵣ Z) :=
  (F ⊗ₛ g.b).mv (assoc .. ≫ᵢ g.act.before B)

structure Ok : Prop where
  free : g.b.Free
  simple : g.b.Simple

end Shot

def BS.fst (F : BS (C ⊗ᵣ A ⊗ᵣ B)) : BS ((C ⊗ᵣ B) ⊗ᵣ A) :=
  F.mv ((braid A B).before C ≫ᵢ (assoc ..).symm)

def BS.snd (F : BS (C ⊗ᵣ A ⊗ᵣ B)) : BS ((C ⊗ᵣ A) ⊗ᵣ B) :=
  F.mv (assoc ..).symm

/-- Three estimates for one-active outputs. -/
structure AdmitEstimates [Fintype ι] (p₀ : Bank R rel) : Prop where
  restrict {U V W : Reg R} {s : Cell rel U} {t : Cell rel V} {F : BS (W ⊗ᵣ U ⊗ᵣ V)} :
    s.Legal → t.Legal → Admit p₀ (s.tensor t) F →
      Admit p₀ s F.fst ∧ Admit p₀ t F.snd
  small {U : Reg R} {s : Cell rel U} {v : ℝ} :
    s.Legal → 0 ≤ v → (∀ i, (s.x i).sq ≤ v) →
    ∀ ε > (0:ℝ), ∃ (W : Reg R) (F : BS (W ⊗ᵣ U)),
      Admit p₀ s F ∧ F.sq ≤ v + ε
  compare {U Z W : Reg R} {s : Cell rel U}
      {F : BS (W ⊗ᵣ U)} {κ : Type} [Fintype κ] [Nonempty κ]
      (g : Shot U Z) (f : κ → Shot U Z) :
    Admit p₀ s F → g.Ok → (∀ j, (f j).Ok) →
    ∀ t, (g.see F).call (BS.roof (fun j => (f j).see F)) t ≤
      𝔼 i, (g.view (s.x i)).call (BS.roof (fun j => (f j).view (s.x i))) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
