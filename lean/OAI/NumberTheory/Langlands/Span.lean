module

public import Mathlib.RingTheory.RingHom.Flat
public import OAI.NumberTheory.Langlands.PerfModuleBasic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Locality of finite-projective dimension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module TensorProduct

namespace PerfLength

section Change
variable {R S M N : Type} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {d : ℕ}

lemma tensor_shortSeq (S : Type) [CommRing S] [Algebra R S] [Flat R S] {K F : Type}
    [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    {i : K →ₗ[R] F} {p : F →ₗ[R] M} (s : ShortSeq i p) :
    ShortSeq (i.baseChange S) (p.baseChange S) :=
  ⟨Flat.lTensor_preserves_injective_linearMap _ s.inj,
    lTensor_exact S s.exact s.surj, LinearMap.lTensor_surjective S s.surj⟩

lemma tensor (h : PerfLength R d M) (S : Type) [CommRing S] [Algebra R S] [Flat R S] :
    PerfLength S d (S ⊗[R] M) := by
  induction d generalizing M with
  | zero =>
    rw [zero_iff] at h ⊢
    exact h.tensor_left S
  | succ d ih =>
    rw [PerfLength] at h
    obtain ⟨_,_,_,_,_,_,_,_,hi,s,hp,hf,hk⟩ := h
    exact intro (tensor_shortSeq S ⟨hi,s,hp⟩) (hf.tensor_left S) (ih hk)

lemma baseChange (h : PerfLength R d M)
    {f : R →+* S} {g : M →ₛₗ[f] N} (hf : f.Flat) (hg : IsBC g) : PerfLength S d N := by
  let := f.toAlgebra
  have : Flat R S := hf
  exact (h.tensor S).congr (IsBC.fromTensor (f := g) hg)

lemma _root_.OAI.NumberTheory.Langlands.PerfModule.baseChange (h : PerfModule R M)
    {f : R →+* S} {g : M →ₛₗ[f] N} (hf : f.Flat) (hg : IsBC g) : PerfModule S N :=
  h.elim fun _ h => ⟨_, h.baseChange hf hg⟩

end Change

section Descend
variable {ι R : Type} [CommRing R] {S : ι → Type}
  [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Flat R (S i)]
  (fp : ∀ (M : Type) [AddCommGroup M] [Module R M],
    (∀ i, FiniteProjective (S i) ((S i) ⊗[R] M)) → FiniteProjective R M)
  (fin : ∀ (M : Type) [AddCommGroup M] [Module R M],
    (∀ i, Module.Finite (S i) ((S i) ⊗[R] M)) → Module.Finite R M)
  {M : Type} [AddCommGroup M] [Module R M]

include fp fin

lemma descend {d : ℕ} (h : ∀ i, PerfLength (S i) d ((S i) ⊗[R] M)) : PerfLength R d M := by
  induction d generalizing M with
  | zero =>
    simp only [zero_iff] at h ⊢
    exact fp M h
  | succ d ih =>
    have := fin M fun i => (h i).finite
    obtain ⟨_,p,hp⟩ := Module.Finite.exists_fin' R M
    have s : ShortSeq (LinearMap.ker p).subtype p :=
      ⟨Subtype.val_injective,p.exact_subtype_ker_map,hp⟩
    apply intro s (.of_instances ..) (ih fun i => ?_)
    exact syzygy (tensor_shortSeq (S i) s) ((FiniteProjective.of_instances ..).tensor_left _) (h i)

lemma descend_module [_root_.Finite ι]
    (h : ∀ i, PerfModule (S i) ((S i) ⊗[R] M)) : PerfModule R M := by
  choose d hd using h
  obtain ⟨n,hn⟩ := (Set.finite_range d).bddAbove
  exact ⟨n, descend fp fin fun i => (hd i).mono (hn ⟨_,rfl⟩)⟩

end Descend

end PerfLength
end OAI.NumberTheory.Langlands

end
end

/-!
# Perfect modules: Zariski descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open TensorProduct Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma FiniteProjective.of_localizationSpan_tensor {s : Set R} (hs : Ideal.span s = ⊤)
    (hp : ∀ x : s, FiniteProjective (Localization.Away x.val) (Localization.Away x.val ⊗[R] M)) :
    FiniteProjective R M := by
  have : FinitePresentation R M :=
    .of_localizationSpan' s hs (Rₚ := fun x => Localization.Away x.val)
      (fun x => TensorProduct.mk R (Localization.Away x.val) M 1) fun x => by
        cases hp x
        exact finitePresentation_of_projective ..
  have : Flat R M :=
    flat_of_isLocalized_span R M s hs _
      (fun x => TensorProduct.mk R (Localization.Away x.val) M 1) fun x => by
        cases hp x
        exact .trans R (Localization.Away x.val) _
  exact ⟨inferInstance,Flat.projective_of_finitePresentation⟩

lemma PerfModule.of_span {s : Set R} (hs : Ideal.span s = ⊤)
    (hp : ∀ x : s, PerfModule (Localization.Away x.val) (Localization.Away x.val ⊗[R] M)) :
    PerfModule R M := by
  obtain ⟨t,ht,h⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  refine PerfLength.descend_module
    (S := fun x : (t : Set R) => Localization.Away x.val)
    (fun _ _ _ => FiniteProjective.of_localizationSpan_tensor h)
    (fun N _ _ => Module.Finite.of_localizationSpan' _ h
      (fun x => TensorProduct.mk R (Localization.Away x.val) N 1))
    (fun x => hp ⟨_,ht x.prop⟩)

lemma RegCoh.of_span {s : Set R} (hs : Ideal.span s = ⊤)
    (hp : ∀ x : s, RegCoh (Localization.Away x.val)) : RegCoh R := by
  intro M _ _ _
  exact .of_span hs (fun x => hp x _)

end OAI.NumberTheory.Langlands
