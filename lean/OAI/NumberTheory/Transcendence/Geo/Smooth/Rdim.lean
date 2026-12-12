module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

public section

open Module
open scoped TensorProduct KaehlerDifferential

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [IsLocalRing A] {f : R →+* A}

lemma FormallySmooth.basis_tangent (h : f.FormallySmooth) (he : f.EssFiniteType) (x : A →+* B) :
    Nonempty (Basis (Fin f.rdim) B (f.Tangent x)) := by
  algebraize [f, x]
  have : Free A Ω[A⁄R] := Module.free_of_flat_of_isLocalRing
  exact ⟨((finBasis A Ω[A⁄R]).baseChange B).dualBasis.map (Tangent.dualEquiv R A B)⟩

lemma FormallySmooth.finrank_tangent (h : f.FormallySmooth) (he : f.EssFiniteType)
    [Nontrivial B] (x : A →+* B) : finrank B (f.Tangent x) = f.rdim := by
  obtain ⟨b⟩ := h.basis_tangent he x
  rw [finrank_eq_card_basis b, Fintype.card_fin]

lemma FormalChart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → A}
    (h : f.FormalChart z) (he : f.EssFiniteType) :
    f.rdim = Nat.card ι := by
  rw [← h.formallySmooth.finrank_tangent he (RingHom.id A),
    (LinearEquiv.ofBijective _ (h.bijective_evalPi _)).finrank_eq]
  let := Fintype.ofFinite ι
  rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma Chart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    f.rdim x = Nat.card ι :=
  h.formal.rdim h.fpAt.essFiniteType

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

private lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Free A (g.Tangent (f.pt a)) := Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

lemma rdim_comp (f : X ⟶ S) (g : S ⟶ T) [Smooth f] [Smooth g] (x : X) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) :=
  (f.smoothAt x).rdim_comp (g.smoothAt _)

lemma rdim_of_etale (f : X ⟶ S) [Etale f] (x : X) : f.rdim x = 0 :=
  (f.etaleAt x).rdim

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X} {j : S' ⟶ S}

lemma SmoothAt.rdim_baseChange (sq : IsPullback i f' f j) {x' : X'}
    (hf : f.SmoothAt (i x')) : f'.rdim x' = f.rdim (i x') := by
  rw [← pt.support_ptOs x'] at hf ⊢
  have hf' := hf.baseChange sq
  rw [← pt.support_pt] at hf ⊢
  rw [← hf'.finrank_tangent, ← hf.finrank_tangent]
  exact (LinearEquiv.ofBijective _ (bijective_dPt_of_isPullback sq rfl)).finrank_eq

lemma rdim_baseChange (sq : IsPullback i f' f j) [Smooth f] (x' : X') :
    f'.rdim x' = f.rdim (i x') :=
  SmoothAt.rdim_baseChange sq (f.smoothAt _)

end AlgebraicGeometry.Scheme.Hom
