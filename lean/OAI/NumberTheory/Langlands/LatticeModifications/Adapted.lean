module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepQuot

import OAI.NumberTheory.Langlands.HasRank.Spanning

/-!
# Adapted bases for modifications

`Adapted z p M e` says in coordinates on `L` via `e : L ≃ₗ[A] ι → A`,
the submodule `M` is precisely where the coordinates indexed by `p`
are multiples of `z`. We show modifications correspond to adapted
coordinates over local rings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Function

variable {A B : Type} [CommRing A] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module A V]
variable {z : A} {π : A →+* B} {L M : Submodule A V} {ι : Type}

/-- Coordinates adapted to a modification in the indices marked by `p`. -/
structure Adapted (z : A) (p : ι → Prop) (M : Submodule A V)
    (e : L ≃ₗ[A] ι → A) : Prop where
  le : M ≤ L
  mem : ∀ x : L, x.val ∈ M ↔ ∀ i, p i → z ∣ e x i

namespace Adapted

variable {p : ι → Prop} {e : L ≃ₗ[A] ι → A}

lemma unique {N : Submodule A V} (h : Adapted z p M e) (h' : Adapted z p N e) :
    M = N :=
  le_antisymm
    (fun x hx => (h'.mem ⟨x,h.le hx⟩).mpr ((h.mem _).mp hx))
    (fun x hx => (h.mem ⟨x,h'.le hx⟩).mpr ((h'.mem _).mp hx))
/-- Selected coordinates over a leg. -/
def select (π : A →+* B) (p : ι → Prop) (e : L ≃ₗ[A] ι → A) :
    L →ₛₗ[π] (Subtype p → B) where
  toFun x i := π (e x i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma select_surj (H : Leg z π) (p : ι → Prop) (e : L ≃ₗ[A] ι → A) :
    Surjective (select π p e) := by
  classical
  intro y
  choose w hw using fun i => H.surjective (y i)
  refine ⟨e.symm (fun i => if h : p i then w ⟨i,h⟩ else 0), funext ?_⟩
  intro i
  change π (e (e.symm _) i.val) = _
  rw [LinearEquiv.apply_symm_apply, dite_eq_left i.property, hw]

lemma select_zero (h : Adapted z p M e) (H : Leg z π) (x : L) :
    select π p e x = 0 ↔ x.val ∈ M := by
  rw [h.mem, funext_iff, Subtype.forall]
  exact forall₂_congr (fun _ _ => H.kernel _)

/-- Identify selected coordinates with coordinates on step quotient. -/
def quotient (h : Adapted z p M e) (H : Leg z π) :
    StepQuot π L M ≃ₗ[B] Subtype p → B :=
  stepQuotEquiv H _ (select_surj H _ _) (h.select_zero H)

@[simp]
lemma quotient_apply (h : Adapted z p M e) (H : Leg z π) (x : L) (i : Subtype p) :
    h.quotient H (stepQuot π L M x) i = π (e x i) :=
  congrFun (stepQuotEquiv_apply H _ (select_surj H _ _) (h.select_zero H) x) i
lemma modification [Finite ι] (h : Adapted z p M e) (H : Leg z π) :
    IsModification z π (Nat.card (Subtype p)) L M :=
  .of_surjective H h.le _ (select_surj H _ _) (h.select_zero H) (HasRank.pi ..)

end Adapted

section Lift

variable [Finite ι] [IsLocalRing A]
  {N : Type} [AddCommGroup N] [Module A N]

/-- Complete coordinates over a local ring. -/
lemma complete_coords (hN : HasRank A N (Nat.card ι)) (p : ι → Prop)
    (f : N →ₗ[A] (Subtype p → A)) (hf : Surjective f) :
    ∃ e : N ≃ₗ[A] ι → A, ∀ x (i : Subtype p), e x i = f x i := by
  classical
  have hex : Exact f.ker.subtype f := by intro x; simp
  have hk := hN.of_exact_left (HasRank.pi ..) hex f.ker.injective_subtype hf
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum, Nat.add_sub_cancel_left] at hk
  obtain ⟨b⟩ := hk.local_basis
  obtain ⟨s,hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  obtain ⟨d,_,hd⟩ := hex.splitSurjectiveEquiv f.ker.injective_subtype ⟨s,hs⟩
  let s₀ : (ι → A) ≃ₗ[A] (Subtype p → A) × ({i // ¬p i} → A) :=
    { Equiv.piEquivPiSubtypeProd p _ with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let s₁ := (d.trans (LinearEquiv.prodComm ..)).trans
    (LinearEquiv.prodCongr (.refl ..) b.equivFun)
  refine ⟨s₁.trans s₀.symm, fun x i => ?_⟩
  change (s₀ (s₀.symm _)).1 i = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrFun (DFunLike.congr_fun hd x).symm i

lemma Leg.complete_coords (H : Leg z π) (hN : HasRank A N (Nat.card ι)) (p : ι → Prop)
    (f : N →ₛₗ[π] (Subtype p → B)) (hf : Surjective f) :
    ∃ e : N ≃ₗ[A] ι → A, ∀ x (i : Subtype p), π (e x i) = f x i := by
  cases subsingleton_or_nontrivial B
  · obtain ⟨b⟩ := hN.local_basis
    exact ⟨b.equivFun, fun _ _ => Subsingleton.elim ..⟩
  let := π.toAlgebra
  let q : (Subtype p → A) →ₗ[A] Subtype p → B :=
    { toFun := fun x i => π (x i)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [Algebra.smul_def]; rfl }
  have hq : Surjective q := fun w => by
    choose v hv using fun i => H.surjective (w i)
    exact ⟨v,funext hv⟩
  let f' : N →ₗ[A] (Subtype p → B) :=
    { f with map_smul' := fun a x => f.map_smul' a x }
  have := hN.projective
  obtain ⟨g,hg⟩ := Module.projective_lifting_property q f' hq
  have h (x) (i) : π (g x i) = f x i := congrFun (DFunLike.congr_fun hg x) i
  have jac : Ideal.span ({z} : Set A) ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.span_singleton_le_iff_mem]
    exact fun hz => (hz.map π).ne_zero H.zero
  have sur : Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top jac
    intro v _
    obtain ⟨x,hx⟩ := hf (q v)
    have dvd (i) : z ∣ v i - g x i :=
      (H.kernel _).mp (by rw [map_sub, h, hx]; exact sub_self _)
    choose w hw using dvd
    rw [show v = g x + z • w from funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hw, add_sub_cancel]]
    exact Submodule.add_mem_sup ⟨x,rfl⟩
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
  obtain ⟨e,he⟩ := _root_.OAI.NumberTheory.Langlands.LatticeModifications.complete_coords hN p g sur
  exact ⟨e,fun x i => (congrArg π (he x i)).trans (h x i)⟩
lemma IsModification.exists_adapted (H : Leg z π)
    (hL : HasRank A L (Nat.card ι)) (p : ι → Prop)
    (h : IsModification z π (Nat.card (Subtype p)) L M) :
    ∃ e, Adapted (L := L) z p M e := by
  obtain ⟨q⟩ : Nonempty (StepQuot π L M ≃ₗ[B] Subtype p → B) := by
    cases subsingleton_or_nontrivial B
    · have : Subsingleton (StepQuot π L M) := Module.subsingleton B _
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    · have := IsLocalRing.of_surjective' π H.surjective
      obtain ⟨b⟩ := h.hasRank.local_basis
      exact ⟨b.equivFun⟩
  obtain ⟨e,he⟩ := H.complete_coords hL p (q.toLinearMap.comp (stepQuot π L M))
    (q.surjective.comp (surjective_stepQuot H))
  refine ⟨e,h.le,fun x => ?_⟩
  rw [← stepQuot_eq_zero H h.smul_mem, ← q.map_eq_zero_iff, funext_iff, Subtype.forall]
  apply forall₂_congr
  intro i hi
  have a : π (e x i) = q (stepQuot π L M x) ⟨i,hi⟩ := he x ⟨i,hi⟩
  rw [← a]; exact H.kernel _

end Lift

end OAI.NumberTheory.Langlands.LatticeModifications
