module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System.Target
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops

/-!
# Addenda: duality, good places and incomplete products
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory GlobalLanglandsGroup
open scoped ComplexConjugate

variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]

namespace System

variable (L : System F E) (σ : E →+* ℂ) (m : ℕ) (ι : QpBar p ≃+* ℂ)

/-- Duality in the same degree; conductor; incomplete products. -/
structure Addenda : Prop where
  artin (v) : ∃ n : ℕ, ((L.rep σ m ι).wd v).artin = n
  dual_data : L.dual.data σ m ι = (L.data σ m ι).bar
  dual_poly (v) : L.dual.poly σ m ι v = (L.poly σ m ι v).map conj
  dual_isobar {A} : L.Matches σ m ι A → L.dual.Matches σ m ι A.dual
  isobar_data {A} : L.Matches σ m ι A →
    L.data σ m ι = A.params.euler.translate (-(m:ℂ)/2)
  incomplete {A} : L.Matches σ m ι A → ∀ S,
    ((L.data σ m ι).omit S).HasContinuation ∧
    (A.params.euler.omit S).HasContinuation ∧
    ((L.data σ m ι).omit S).L = (A.params.euler.omit S).L.translate (-(m:ℂ)/2)

end System

namespace CoeffSystem

variable (L : CoeffSystem F E) (σ : E →+* ℂ) (d : ℕ) (ι : QpBar p ≃+* ℂ)

/-- Duality in complementary degrees; additional good place assertions. -/
structure Final : Prop where
  dual {i j A} : i + j = 2*d → L.system.Matches σ i ι A →
    L.system.dual.Matches σ j ι A.dual
  cross {i j : ℕ} : i + j = 2*d →
    (L.system.dual.completion σ i ι).reflect (i+1) =
      (L.system.dual.completion σ j ι).reflect (d+1)
  norm (m) {v} : L.GoodModel σ v → v.p.val ≠ p →
    ∀ z ∈ (L.system.rep σ m ι).gFrobRoots v, ‖ι z‖ = (v.q : ℝ) ^ ((m:ℝ)/2)
  isobar (m) {v A} : L.GoodModel σ v → L.system.Matches σ m ι A →
    A.Unramified v ∧ A.params.euler.roots v = A.satake v

end CoeffSystem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
