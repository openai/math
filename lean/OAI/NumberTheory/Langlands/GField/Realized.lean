module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Langlands.LFieldVisible
public import Mathlib.FieldTheory.Galois.GaloisClosure

import OAI.NumberTheory.Langlands.GField.Globalize
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.Place.Map

/-!
# Local subfield realized by a global field

Fix a localization at p. We can arrange a global Galois field to
give a chosen local Galois extension exactly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GField

variable {p : ℕ} [Fact p.Prime]
variable (F : GField) (α : ClosureHom ℚ ℚ_[p])

open IntermediateField

private def sub : IntermediateField ℚ_[p] (AlgClosure ℚ_[p]) :=
  IntermediateField.adjoin _ (Set.range (F.localEmb α))

private lemma sub_fix :
    (sub F α).fixingSubgroup = (F.localProj α).ker := by
  ext t
  have m (x) : t (F.localEmb α x) = F.localEmb α x ↔ F.localProj α t x = x := by
    rw [← F.localEmb_localProj, (F.localEmb α).injective.eq_iff]
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    ext x
    exact (m x).mp (h _ (subset_adjoin _ _ ⟨_, rfl⟩))
  · intro h x hx
    induction hx using adjoin_induction with
    | mem x hx =>
      obtain ⟨x,rfl⟩ := hx
      rw [m, h]
      rfl
    | algebraMap => exact t.commutes _
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]
    | inv _ _ h => rw [map_inv₀, h]

public def rvExt : FiniteGaloisIntermediateField ℚ_[p] (AlgClosure ℚ_[p]) where
  toIntermediateField := sub F α
  finiteDimensional := by
    rw [← InfiniteGalois.isOpen_iff_finite, sub_fix]
    have h : (F.localProj α).ker.carrier = α.galMap ⁻¹' (F.U : Set _) := by
      ext
      exact F.proj_eq_one
    rw [h]
    exact F.U.isOpen.preimage α.galMap.continuous
  isGalois := by
    rw [← InfiniteGalois.normal_iff_isGalois, sub_fix]
    infer_instance

public lemma rvExt_field :
    (F.rvExt α).toIntermediateField =
      IntermediateField.adjoin ℚ_[p] (Set.range (F.localEmb α)) := by rfl

public lemma rvExt_fix : (F.rvExt α).fixingSubgroup = (F.localProj α).ker := sub_fix F α

public lemma rvExt_mem_fix (t : AbsGal ℚ_[p]) :
    t ∈ (F.rvExt α).fixingSubgroup ↔ α.galMap t ∈ F.U := by
  rw [rvExt_fix]
  exact F.proj_eq_one

public lemma rvExt_mono {F K : GField} (h : F ≤ K) :
    F.rvExt α ≤ K.rvExt α := by
  rw [FiniteGaloisIntermediateField.le_iff, rvExt_field, rvExt_field]
  apply adjoin.mono
  rintro _ ⟨x,rfl⟩
  exact ⟨incl h x, by simp [LField.localEmb]⟩


variable (L : FiniteGaloisIntermediateField ℚ_[p] (AlgClosure ℚ_[p]))

private def fixing : OpenSubgroup (AbsGal ℚ_[p]) :=
  ⟨L.fixingSubgroup, (InfiniteGalois.isOpen_iff_finite _).mpr L.finiteDimensional⟩

private lemma normal : (fixing L).toSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois _).mpr L.isGalois

private lemma eq (h : ∀ t, α.galMap t ∈ F.U ↔ t ∈ fixing L) :
    F.rvExt α = L := by
  have e : (F.rvExt α).fixingSubgroup = L.fixingSubgroup := by
    ext t
    exact (rvExt_mem_fix ..).trans (h t)
  have E : (F.rvExt α).toIntermediateField = L.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField, ← e,
      InfiniteGalois.fixedField_fixingSubgroup]
  exact le_antisymm E.le E.ge

public lemma globalizeExt (h : F.rvExt α ≤ L) : ∃ K ≥ F, K.rvExt α = L := by
  have hf : ∀ σ ∈ fixing L, α.galMap σ ∈ F.U := fun σ hσ =>
    (rvExt_mem_fix ..).mp (fixingSubgroup_antitone h hσ)
  obtain ⟨K,hk,k⟩ := globalizeAbove F α _ (normal L) hf
  exact ⟨K,hk,eq _ _ _ k⟩

public lemma globalizeExtReal : ∃ K : GField, NumberField.IsTotallyReal K ∧ K.rvExt α = L := by
  obtain ⟨K,hk,k⟩ := globalizeSingle α _ (normal L)
  exact ⟨K,hk,eq _ _ _ k⟩

private lemma rvExt_le (β : ClosureHom ℚ ℚ_[p]) : F.rvExt α ≤ F.rvExt β := by
  rw [FiniteGaloisIntermediateField.le_iff, rvExt_field, rvExt_field]
  obtain ⟨σ,h⟩ := β.exists_auto α (Subsingleton.elim ..)
  apply adjoin.mono
  rintro _ ⟨x,rfl⟩
  exact ⟨F.proj σ x, by rw [← h]; exact congrArg β.bar (F.emb_proj ..)⟩

public lemma rvExt_eq (β : ClosureHom ℚ ℚ_[p]) : F.rvExt α = F.rvExt β :=
  le_antisymm (rvExt_le ..) (rvExt_le ..)

public def rvEmb : F →+* F.rvExt α :=
  (F.localEmb α).codRestrict _ (fun x => subset_adjoin _ _ ⟨x, rfl⟩)

@[simp] public lemma val_rvEmb (x) : (F.rvEmb α x).val = F.localEmb α x := by rfl

public lemma norm_rvEmb (x) : ‖F.rvEmb α x‖ = (F.visible α).toPlace.abv x :=
  F.norm_localEmb α x


private lemma existsIso :
    ∃ e : (F.visible α).Comp ≃+* F.rvExt α, Isometry e ∧
      ∀ x, e (algebraMap F _ x) = F.rvEmb α x := by
  have : CompleteSpace (F.rvExt α) :=
    FiniteDimensional.complete ℚ_[p] (F.rvExt α)
  let e := (F.visible α).toPlace.extend _ (F.norm_rvEmb α)
  have he : Isometry e := Place.isometry_extend _ _ _
  let j := (F.rvExt α).val.toRingHom.comp e
  have hj : Isometry j := isometry_subtype_coe.comp he
  have je (x) : j (algebraMap F _ x) = F.localEmb α x :=
    congrArg Subtype.val (Place.extend_algebraMap _ _ (F.norm_rvEmb α) x)
  have surj : Function.Surjective e := by
    intro x
    have : x.val ∈ Set.range j := by
      rcases x with ⟨x,hx⟩
      change x ∈ Set.range j
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨x,rfl⟩ := hx
        exact ⟨_, je x⟩
      | algebraMap a =>
        refine (Padic.denseRange_ratCast p).induction_on a
          (hj.isClosedEmbedding.isClosed_range.preimage (isometry_algebraMap _ _).continuous)
          (fun r => ⟨r, by simp⟩)
      | add => exact j.range.add_mem ‹_› ‹_›
      | mul => exact j.range.mul_mem ‹_› ‹_›
      | inv x _ ih =>
        obtain ⟨y,rfl⟩ := ih
        exact ⟨_, map_inv₀ j y⟩
    obtain ⟨y,hy⟩ := this
    exact ⟨y,Subtype.ext hy⟩
  exact ⟨RingEquiv.ofBijective e ⟨he.injective, surj⟩, he, Place.extend_algebraMap _ _ _⟩

public def rvIso : (F.visible α).Comp ≃+* F.rvExt α :=
  (existsIso F α).choose

public lemma rvIso_isometry : Isometry (F.rvIso α) :=
  (existsIso F α).choose_spec.1

@[simp] public lemma rvIso_algebraMap (x) :
    F.rvIso α (algebraMap F _ x) = F.rvEmb α x :=
  (existsIso F α).choose_spec.2 x

public lemma rvEmb_dense : DenseRange (F.rvEmb α) := by
  rw [show ⇑(F.rvEmb α) = (F.rvIso α) ∘ (algebraMap F _) by ext; simp]
  exact (F.rvIso α).surjective.denseRange.comp (F.visible α).toPlace.denseRange
    (rvIso_isometry F α).continuous

end OAI.NumberTheory.Langlands.GField
