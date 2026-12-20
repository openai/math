module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalComparison
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.CycleAxioms
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Lattice


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open Arith.Local FinitePlaces

namespace CohRel

variable (E : Type) [Field E] {M : Type u} [AddCommGroup M] [Module E M]
variable {ι : Type} [Fintype ι] (x : ι → M)

def space : Submodule E (ι → E) :=
  (Fintype.linearCombination E x).ker

lemma mem_space (a) : a ∈ space E x ↔ ∑ i, a i • x i = 0 :=
  Iff.rfl

/-- Rational relations. -/
def rat [CharZero E] : Submodule ℚ (ι → ℚ) where
  carrier := {a | (fun i => ↑(a i)) ∈ space E x}
  zero_mem' := by simp [mem_space]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Rat.cast_add] at *
    exact (space E x).add_mem ha hb
  smul_mem' := by
    intro a b hb
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Rat.cast_mul] at *
    exact (space E x).smul_mem (a : E) hb

lemma mem_rat [CharZero E] (a) :
    a ∈ rat E x ↔ ∑ i, (a i : E) • x i = 0 :=
  Iff.rfl

/-- W gives exactly the relations, by extension of scalars. -/
structure Form (W : Submodule ℚ (ι → ℚ)) : Prop where
  test (a : ι → ℚ) : a ∈ W ↔ (fun i => (a i : E)) ∈ space E x
  span : space E x = Submodule.span E ((fun a i => (a i : E)) '' (W : Set (ι → ℚ)))
  dim : Module.finrank ℚ W = Module.finrank E (space E x)

end CohRel

class SmallComparison : Prop extends ComparisonExistence.{1}

/-- Extraction of ℓ-components from the adèlic comparison. -/
class AdelicComponents : Prop where
  ext {p : ℕ} {k : Type} [Field k] {H : Coh.{u} k qbar}
    (h : H.Adelically p) {ℓ : ℕ} [Fact ℓ.Prime] (hl : ℓ ≠ p)
    (σ : qbar →+* Qpbar ℓ) :
    Nonempty (H.Ext ((etaleQ k ℓ).extend (algebraMap ℚ_[ℓ] (Qpbar ℓ))) σ SQP)

open CohRel

/-- A common rational relation module for the cycle list. -/
structure CycleRelations (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [CharP k p] {X : SchFT k} {r : ℕ} {ι : Type} [Fintype ι]
    (Z : ι → X.Cycles r) (W : Submodule ℚ (ι → ℚ)) : Prop where
  etale {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k) :
    Form ℚ_[ℓ] ((etaleQ.cl z X r) ∘ Z) W
  crys : Form (crysQ.K p k) ((crysQ.cl p k X r) ∘ Z) W

/-- Master cycle comparison (used by the cycle algorithm). -/
class ComparisonLaws : Prop where
  good {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {H : Coh.{u} k qbar} (h : H.Adelically p) : H.Good

  relations {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {H : Coh.{u} k qbar} (h : H.LocalComparison p) {g : H.g (line k) 2} (ng : g ≠ 0)
    {X : SchFT k} (hx : SP X) {r : ℕ} {ι : Type} [Fintype ι] (Z : ι → X.Cycles r) :
    let x := (H.cycle (H.c1Of g) X r) ∘ Z
    let W := rat qbar x
    Form qbar x W ∧ CycleRelations p Z W

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
