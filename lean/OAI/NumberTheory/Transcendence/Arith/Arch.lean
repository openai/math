module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Complex conjugations

We parametrize complex conjugations via all elements of GQ. Over
totally real fields, each belongs to GK. More generally it belongs
to GK exactly if the embedding of K is real.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped ComplexConjugate


/-- Standard complex conjugation on the algebraic numbers. -/
def conjQ : GQ :=
  galRes (Complex.conjAe.restrictScalars ℚ)

@[simp] theorem coe_conjQ (x : qbar) : (conjQ x : ℂ) = conj (x : ℂ) := by
  rw [conjQ, coe_galRes]
  rfl

@[simp] theorem conjQ_mul_self : conjQ * conjQ = 1 := by ext; simp

/-- Complex conjugation with respect to g, regarded as an embedding qbar → ℂ. -/
def archConj (g : GQ) : GQ :=
  g⁻¹ * conjQ * g

@[simp] theorem apply_archConj (g : GQ) (x : qbar) :
    g (archConj g x) = conjQ (g x) := by
  simp [archConj]

@[simp] theorem archConj_one : archConj 1 = conjQ := by simp [archConj]

theorem archConj_mul (g h : GQ) :
    archConj (g * h) = h⁻¹ * archConj g * h := by simp [archConj, mul_assoc]

@[simp] theorem archConj_mul_self (g : GQ) :
    archConj g * archConj g = 1 := by simp [archConj, mul_assoc, ← mul_assoc conjQ conjQ]

variable (K : IntermediateField ℚ ℂ) [NumberField K]

def archEmb (g : GQ) : K →+* ℂ :=
  (qbar.val.comp (g.toAlgHom.comp (inclQbar K))).toRingHom

theorem archEmb_apply (g : GQ) (x : K) :
    archEmb K g x = (g (inclQbar K x) : ℂ) := rfl

theorem archEmb_surjective : Function.Surjective (archEmb K) := by
  intro f
  let := f.toAlgebra
  let := (inclQbar K).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K qbar := .tower_top (K := ℚ) _
  let F : qbar →ₐ[K] ℂ := IsAlgClosed.lift
  let φ := F.toRingHom.toRatAlgHom
  refine ⟨φ.restrictNormal' qbar, RingHom.ext fun x => ?_⟩
  exact (φ.restrictNormal_commutes qbar (inclQbar K x)).trans (F.commutes x)

theorem archConj_mem_GK_iff (g : GQ) :
    archConj g ∈ GK K ↔ ComplexEmbedding.IsReal (archEmb K g) := by
  rw [mem_GK_iff_incl, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
  apply forall_congr'
  intro x
  rw [← g.injective.eq_iff, apply_archConj, Subtype.ext_iff, coe_conjQ]
  rfl

theorem archConj_mem_GK [IsTotallyReal K] (g : GQ) :
    archConj g ∈ GK K :=
  (archConj_mem_GK_iff K g).mpr (IsTotallyReal.complexEmbedding_isReal _)

theorem totallyReal_iff_archConj :
    IsTotallyReal K ↔ ∀ g, archConj g ∈ GK K := by
  refine ⟨fun _ => archConj_mem_GK K, fun h => ⟨fun v => ?_⟩⟩
  obtain ⟨g,hg⟩ := archEmb_surjective K v.embedding
  rw [InfinitePlace.isReal_iff, ← hg, ← archConj_mem_GK_iff]
  exact h g

theorem totallyComplex_iff_archConj :
    IsTotallyComplex K ↔ ∀ g, archConj g ∉ GK K := by
  rw [isTotallyComplex_iff]
  simp_rw [← InfinitePlace.not_isReal_iff_isComplex, archConj_mem_GK_iff]
  constructor
  · intro h g
    rw [← InfinitePlace.isReal_mk_iff]
    exact h _
  · intro h v
    obtain ⟨g,hg⟩ := archEmb_surjective K v.embedding
    rw [InfinitePlace.isReal_iff, ← hg]
    exact h g

variable [IsTotallyReal K]

/-- Complex conjugation over K, via g. -/
def archConjK (g : GQ) : GK K :=
  ⟨archConj g, archConj_mem_GK K g⟩

@[simp] theorem coe_archConjK (g : GQ) :
    (archConjK K g : GQ) = archConj g := rfl

@[simp] theorem archConjK_mul_self (g : GQ) :
    archConjK K g * archConjK K g = 1 :=
  Subtype.ext (archConj_mul_self g)

theorem archConjK_mul (g : GQ) (h : GK K) :
    archConjK K (g * h) = h⁻¹ * archConjK K g * h :=
  Subtype.ext (archConj_mul g h)

end OAI.NumberTheory.Transcendence.Arith
