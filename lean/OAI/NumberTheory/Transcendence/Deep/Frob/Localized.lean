module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Localization.Basic

/-!
# Squares that are pushouts up to localization

The localized pushout criterion says one can detect a square of this form
by a simple lifting property against local ring maps. Conversely one has
unique lifting for any such test.
-/

@[expose] public section
noncomputable section

namespace RingHom

open Algebra.TensorProduct
open scoped TensorProduct

universe u v

variable {R : Type*} {A : Type u} {B : Type v} {C : Type*}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing C]

section Alg

variable [Algebra R A] [Algebra R B]

/-- The ring map out of the tensor product. -/
def tensorDesc (i : A →+* C) (j : B →+* C)
    (h : i.comp (algebraMap R A) = j.comp (algebraMap R B)) :
    A ⊗[R] B →+* C :=
  letI := (i.comp (algebraMap R A)).toAlgebra
  let a : A →ₐ[R] C := ⟨i, fun _ => rfl⟩
  let b : B →ₐ[R] C := ⟨j, DFunLike.congr_fun h.symm⟩
  (lift a b (fun _ _ => mul_comm ..)).toRingHom
variable {i : A →+* C} {j : B →+* C}
variable (h : i.comp (algebraMap R A) = j.comp (algebraMap R B))

@[simp]
lemma tensorDesc_tmul (x : A) (y : B) :
    tensorDesc i j h (x ⊗ₜ y) = i x * j y := rfl

lemma tensorDesc_inl :
    (tensorDesc i j h).comp includeLeftRingHom = i :=
  RingHom.ext fun x => by change tensorDesc i j h (x ⊗ₜ 1) = _; simp

lemma tensorDesc_inr :
    (tensorDesc i j h).comp includeRight.toRingHom = j :=
  RingHom.ext fun x => by change tensorDesc i j h (1 ⊗ₜ x) = _; simp

end Alg

/-- A square in which the map from the tensor product is a localization. -/
structure LocalizedPushout (f : R →+* A) (g : R →+* B) (i : A →+* C) (j : B →+* C) : Prop where
  comm : i.comp f = j.comp g
  localization :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (tensorDesc (R := R) i j comm).toAlgebra
    ∃ M : Submonoid (A ⊗[R] B), IsLocalization M C

namespace LocalizedPushout

variable {f : R →+* A} {g : R →+* B} {i : A →+* C} {j : B →+* C}
variable {S T : Type*} [CommRing S] [CommRing T]
lemma hom_ext (h : LocalizedPushout f g i j)
    {a b : C →+* T} (ha : a.comp i = b.comp i) (hb : a.comp j = b.comp j) :
    a = b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (tensorDesc (R := R) i j h.comm).toAlgebra
  obtain ⟨M, _⟩ := h.localization
  apply IsLocalization.ringHom_ext M
  change a.comp (tensorDesc _ _ _) = b.comp (tensorDesc _ _ _)
  exact ringHom_ext (by rw [comp_assoc, comp_assoc, tensorDesc_inl, ha])
    (by rw [comp_assoc, comp_assoc, tensorDesc_inr, hb])

lemma lift (h : LocalizedPushout f g i j)
    (q : T →+* S) [IsLocalHom q]
    (a : A →+* T) (b : B →+* T) (hab : a.comp f = b.comp g)
    (c : C →+* S)
    (ha : q.comp a = c.comp i) (hb : q.comp b = c.comp j) :
    ∃ d : C →+* T, q.comp d = c ∧ d.comp i = a ∧ d.comp j = b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let k := tensorDesc (R := R) i j h.comm
  let := k.toAlgebra
  obtain ⟨M, _⟩ := h.localization
  let l := tensorDesc (R := R) a b hab
  have e : q.comp l = c.comp k := by
    dsimp only [l, k]
    exact ringHom_ext
      (by rw [comp_assoc, comp_assoc, tensorDesc_inl, tensorDesc_inl, ha])
      (by rw [comp_assoc, comp_assoc, tensorDesc_inr, tensorDesc_inr, hb])
  have u (m : M) : IsUnit (l m) := by
    apply isUnit_of_map_unit q
    rw [← comp_apply, e]
    exact (IsLocalization.map_units C m).map c
  let d : C →+* T := IsLocalization.lift u
  have hd : d.comp (tensorDesc _ _ h.comm) = tensorDesc (R := R) _ _ hab :=
    IsLocalization.lift_comp u
  have h₁ : d.comp i = a := by
    rw [← tensorDesc_inl (R := R) h.comm, ← comp_assoc, hd, tensorDesc_inl]
  have h₂ : d.comp j = b := by
    rw [← tensorDesc_inr (R := R) h.comm, ← comp_assoc, hd, tensorDesc_inr]
  exact ⟨d, h.hom_ext (by rw [comp_assoc, h₁, ha]) (by rw [comp_assoc, h₂, hb]), h₁, h₂⟩

end LocalizedPushout

lemma localization_of_liftLocal [Algebra A C]
    (h : ∀ (T : Type u) [CommRing T] (i : A →+* T)
      (q : T →+* C) [IsLocalHom q], q.comp i = algebraMap A C →
      ∃ d : C →+* T, q.comp d = RingHom.id _ ∧ d.comp (algebraMap A C) = i) :
    ∃ M : Submonoid A, IsLocalization M C := by
  let M := (IsUnit.submonoid C).comap (algebraMap A C)
  have hu (m : M) : IsUnit (algebraMap A C m) := m.2
  let q : Localization M →+* C := IsLocalization.lift hu
  have hq : q.comp (algebraMap A _) = algebraMap A C := IsLocalization.lift_comp hu
  have : IsLocalHom q := by
    constructor
    intro z hz
    obtain ⟨⟨a, m⟩, e⟩ := IsLocalization.surj M z
    have ha : IsUnit (algebraMap A C a) := by
      rw [← hq, comp_apply, ← e, map_mul]
      exact hz.mul ((IsLocalization.map_units _ m).map q)
    have hu' := IsLocalization.map_units (Localization M) (⟨a, ha⟩ : M)
    exact isUnit_of_mul_isUnit_left (e.symm ▸ hu')
  obtain ⟨d, hd, hk⟩ := h _ _ q hq
  have hom : d.comp q = RingHom.id _ :=
    IsLocalization.ringHom_ext M (by rw [comp_assoc, hq, hk, id_comp])
  let e : Localization M ≃ₐ[A] C := {
    q with
    invFun := d
    left_inv := DFunLike.congr_fun hom
    right_inv := DFunLike.congr_fun hd
    commutes' := DFunLike.congr_fun hq }
  exact ⟨M, IsLocalization.isLocalization_of_algEquiv M e⟩

namespace LocalizedPushout

variable {f : R →+* A} {g : R →+* B} {i : A →+* C} {j : B →+* C}

lemma of_liftLocal (comm : i.comp f = j.comp g)
    (h : ∀ (T : Type (max u v)) [CommRing T]
      (q : T →+* C) [IsLocalHom q]
      (a : A →+* T) (b : B →+* T),
      a.comp f = b.comp g → q.comp a = i → q.comp b = j →
      ∃ d : C →+* T, q.comp d = RingHom.id _ ∧ d.comp i = a ∧ d.comp j = b) :
    LocalizedPushout f g i j := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (tensorDesc (R := R) i j comm).toAlgebra
  refine ⟨comm, localization_of_liftLocal ?_⟩
  intro T _ t q _ hq
  change q.comp t = tensorDesc _ _ comm at hq
  obtain ⟨d, hd, ha, hb⟩ := h T q (t.comp includeLeftRingHom)
    (t.comp includeRight.toRingHom)
    (by rw [comp_assoc, comp_assoc]; exact congrArg _ includeLeftRingHom_comp_algebraMap)
    (by rw [← comp_assoc, hq, tensorDesc_inl])
    (by rw [← comp_assoc, hq, tensorDesc_inr])
  refine ⟨d, hd, ?_⟩
  change d.comp (tensorDesc _ _ comm) = _
  exact ringHom_ext (by rw [comp_assoc, tensorDesc_inl, ha])
    (by rw [comp_assoc, tensorDesc_inr, hb])

lemma flip (h : LocalizedPushout f g i j) : LocalizedPushout g f j i := by
  refine of_liftLocal h.comm.symm ?_
  intro T _ q _ b a hab hb ha
  obtain ⟨d, hd, ha', hb'⟩ := h.lift q a b hab.symm (RingHom.id C) ha hb
  exact ⟨d, hd, hb', ha'⟩

end LocalizedPushout
end RingHom
