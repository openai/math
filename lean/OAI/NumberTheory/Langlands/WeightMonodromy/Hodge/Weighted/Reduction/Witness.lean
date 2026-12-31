module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chorus
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
import OAI.NumberTheory.Langlands.RowsNormalize
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Translate
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Normalization over the rationals

Core models can be taken with arithmetic field containing any fixed finite
number field in the coefficient closure, so a height condition transfers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open ArithmeticGeometry.Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

/-- The pair of a class function f and its representation is covered by
core models. -/
def Witness (f : AbsGal ℚ → QpBar p) (X : FRep (QpBar p) (AbsGal ℚ)) :=
  ∀ E : IntermediateField ℚ (QpBar p), FiniteDimensional ℚ E →
    ∃ c : Core p, c.obs = (fun v => f v.aFrob) ∧ c.rep.Iso X ∧ (E : Set _) ⊆ Set.range c.emb

private theorem cover (D : Type) [Field D] [IsAlgClosed D] (E : Type)
    [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Algebra E D] :
    ∃ σ : AlgClosure ℚ →+* D, ∀ᶠ L : LField in atTop, ∀ y : E,
      algebraMap E D y ∈ Set.range (σ.comp L.emb) := by
  have := Algebra.IsAlgebraic.of_finite ℚ E
  let i : E →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  let := i.toAlgebra
  have : Algebra.IsAlgebraic E (AlgClosure ℚ) := .tower_top (K:=ℚ) _
  let σ : AlgClosure ℚ →ₐ[E] D := IsAlgClosed.lift
  let L : LField := ⟨i.fieldRange, Module.Finite.equiv i.equivFieldRange.toLinearEquiv⟩
  refine ⟨σ.toRingHom,?_⟩
  filter_upwards [eventually_ge_atTop L] with M le y
  obtain ⟨z,hz⟩ := LField.mem_subfield.mp ((LField.subfield_le.mpr le)
    (show i y ∈ L.subfield from ⟨_,rfl⟩))
  exact ⟨z,by rw [RingHom.comp_apply,hz]; exact σ.commutes y⟩

variable {f : AbsGal ℚ → QpBar p} {X : FRep (QpBar p) (AbsGal ℚ)}

private theorem witness
    (h : ∀ σ : AlgClosure ℚ →+* QpBar p, ∀ᶠ L : LField in atTop,
      ∀ (u : FinPlace L) (τ : PEmbedding p u.Comp),
      pEmbeddingRes ⟨u,τ⟩ = σ.comp L.emb →
      ∃ (γ : L) (R : Rows (AbsGal ℚ) u.Comp), γ ≠ 0 ∧
        (∀ g, τ.val (R.coeff g) = pEmbeddingRes ⟨u,τ⟩ γ * f g) ∧
        (R.rep.map τ.val).Iso X) :
    Witness f X := by
  intro E fin
  obtain ⟨σ,hσ⟩ := @cover (QpBar p) _ _ E _ _ fin _
  obtain ⟨L,hl,mk⟩ := (hσ.and (h σ)).exists
  obtain ⟨⟨u,τ⟩,e⟩ := pEmbeddingRes_surjective (σ.comp L.emb)
  obtain ⟨γ,R,n,a,b⟩ := mk u τ e
  let c : Core p :=
    ⟨L,u.Comp,algebraMap _ _,u.toPlace.denseRange,τ.val,τ.property,R,γ,n⟩
  refine ⟨c,?_,b,?_⟩
  · funext v
    change τ.val (R.coeff _) / pEmbeddingRes ⟨u,τ⟩ γ = _
    rw [a,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr n)]
  · intro x hx
    have := hl ⟨x,hx⟩
    rw [←e] at this
    exact this

theorem witness_chorus {I : Type} [Fintype I] [Nonempty I]
    {c : Chorus (QpBar p) (AbsGal ℚ) I} (full : c.Full)
    (cont : ∀ i, (c.V i).IsContinuous) :
    Witness c.char c.translations := by
  apply witness
  intro σ
  filter_upwards [full.normalize cont σ] with L h u τ e
  obtain ⟨γ,R,-,n⟩ := h u τ e
  exact ⟨γ,R,n.nonzero,n.coeff,n.iso⟩

theorem witness_translate (h : FrobeniusFunction f) (ne : f ≠ 0) :
    Witness f (translateRep h.finite) := by
  apply witness
  intro σ
  filter_upwards [Rows.eventually_translate σ h.finite h.continuous h.central ne]
    with L m u τ e
  obtain ⟨z,n,b⟩ := m u τ e
  obtain ⟨γ,hγ,-⟩ := FinPlace.exists_abv_one n
  obtain ⟨R,a⟩ := b _ ((u.toPlace.norm_algebraMap γ).trans hγ)
  have nz : γ ≠ 0 := by
    rintro rfl
    exact (norm_ne_zero_iff.mpr n) (hγ.symm.trans (map_zero _))
  have nz' := (map_ne_zero (pEmbeddingRes ⟨u,τ⟩)).mpr nz
  exact ⟨γ,R,nz,a,R.map_iso_translateRep _ _ nz' a⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
