module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.AbsoluteDefs
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Field automorphisms and conjugation of base fields
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Function

variable {K L M : IntermediateField ℚ ℂ} {σ τ : GalC}

lemma galCRes_surjective : Surjective galCRes :=
  galRes_surjective.comp galCEqv.surjective

lemma resBot_surjective : Surjective resBot :=
  fun g => let ⟨σ, h⟩ := galCRes_surjective g.val; ⟨σ, Subtype.ext h⟩

lemma galCRes_mem_GK_of_le (h : K ≤ qbar) :
    galCRes σ ∈ GK K ↔ Fixes σ K := by
  refine ⟨fun hs x => ?_, fun hx => hx.galCRes_mem⟩
  let y : qbar := ⟨x, h x.property⟩
  exact (galCRes_coe σ y).symm.trans (Subtype.ext_iff.mp ((mem_GK K).mp hs y x.property))

lemma galCRes_mem_GK [NumberField K] :
    galCRes σ ∈ GK K ↔ Fixes σ K :=
  galCRes_mem_GK_of_le (nf_le_qbar K)

lemma exists_resGK [NumberField K] (g : GK K) :
    ∃ σ : GalC, ∃ h : Fixes σ K, h.resGK = g := by
  obtain ⟨σ, h⟩ := galCRes_surjective g.val
  exact ⟨σ, galCRes_mem_GK.mp (h.symm ▸ g.property), Subtype.ext h⟩

lemma fixes_qbar_iff : Fixes σ qbar ↔ galCRes σ = 1 := by
  rw [← galCRes_mem_GK_of_le le_rfl, GK_qbar, Subgroup.mem_bot]

namespace ConjugateField

lemma refl (K : IntermediateField ℚ ℂ) : ConjugateField 1 K K := fun _ => Iff.rfl

lemma trans (h : ConjugateField σ K L) (h' : ConjugateField τ L M) :
    ConjugateField (τ * σ) K M :=
  fun x => (h x).trans (h' _)

lemma symm (h : ConjugateField σ K L) : ConjugateField σ⁻¹ L K := by
  intro x
  rw [h _, show σ⁻¹ = σ.symm from rfl, RingEquiv.apply_symm_apply]

lemma unique (h : ConjugateField σ K L) (h' : ConjugateField σ K M) : L = M :=
  IntermediateField.ext fun x => (h.symm x).trans (h'.symm x).symm

lemma _root_.OAI.NumberTheory.Transcendence.Groups.Fixes.conjugateField (h : Fixes σ K) :
    ConjugateField σ K K := by
  intro x
  have hs (y : ℂ) (hy : y ∈ K) : σ y = y := h ⟨y, hy⟩
  exact ⟨fun hx => (hs x hx).symm ▸ hx, fun hx => σ.injective (hs _ hx) ▸ hx⟩

lemma of_qbar (σ : GalC) : ConjugateField σ qbar qbar := by
  have hs (τ : GalC) (y : ℂ) (hy : y ∈ qbar) : τ y ∈ qbar :=
    galCRes_coe τ ⟨y, hy⟩ ▸ (galCRes τ ⟨y, hy⟩).property
  exact fun x => ⟨hs σ x, fun hx => σ.symm_apply_apply x ▸ hs σ.symm _ hx⟩

lemma fixes (h : ConjugateField σ K L) {τ' : GalC} (hc : σ * τ = τ' * σ)
    (ht : Fixes τ K) : Fixes τ' L := by
  intro y
  change τ' (y : ℂ) = y
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := σ.surjective y
  change (τ' * σ) x = σ x
  rw [← hc]
  exact congrArg σ (ht ⟨x, (h _).mpr hy⟩)

variable {A : Type} [HasSigma A]

lemma isRationalPoint (h : ConjugateField σ K L) {x : A} (hx : IsRationalPoint K x) :
    IsRationalPoint L (twist σ x) := by
  intro τ ht
  have hc : Fixes (σ⁻¹ * τ * σ) K := h.symm.fixes (by simp) ht
  rw [← twist_trans]
  conv_rhs => rw [← hx _ hc, ← twist_trans]
  congr 1
  exact (show τ * σ = σ * (σ⁻¹ * τ * σ) by group)

lemma definedOver (h : ConjugateField σ K L) {s : Set A} (hs : DefinedOver K s) :
    DefinedOver L (twist σ '' s) := by
  rintro τ ht _ ⟨x, hx, rfl⟩
  have hc : Fixes (σ⁻¹ * τ * σ) K := h.symm.fixes (by simp) ht
  refine ⟨_, hs _ hc hx, ?_⟩
  rw [← twist_trans, ← twist_trans]
  congr 1
  exact (show σ * (σ⁻¹ * τ * σ) = τ * σ by group)

lemma mem_GK (h : ConjugateField σ K L) {g g' : GQ}
    (he : galCRes σ * g = g' * galCRes σ) (hg : g ∈ GK K) : g' ∈ GK L := by
  rw [OAI.NumberTheory.Transcendence.mem_GK] at *
  intro y hy
  obtain ⟨x, rfl⟩ := (galCRes σ).surjective y
  rw [galCRes_coe] at hy
  change (g' * galCRes σ) x = _
  rw [← he, AlgEquiv.mul_apply, hg x ((h _).mpr hy)]

lemma exists_left (h : ConjugateField σ K L) (g' : GK L) :
    ∃ g : GK K, galCRes σ * g.val = g'.val * galCRes σ :=
  have he : galCRes σ⁻¹ * g'.val = ((galCRes σ)⁻¹ * g'.val * galCRes σ) * galCRes σ⁻¹ := by simp
  ⟨⟨_, h.symm.mem_GK he g'.property⟩, by simp [← mul_assoc]⟩

lemma exists_right (h : ConjugateField σ K L) (g : GK K) :
    ∃ g' : GK L, galCRes σ * g.val = g'.val * galCRes σ :=
  have he : galCRes σ * g.val = (galCRes σ * g.val * (galCRes σ)⁻¹) * galCRes σ := by simp
  ⟨⟨_, h.mem_GK he g.property⟩, he⟩

end ConjugateField
end OAI.NumberTheory.Transcendence.Groups
