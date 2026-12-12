module

public import OAI.NumberTheory.Transcendence.Lefschetz.SpaceCart
public import OAI.NumberTheory.Transcendence.Lefschetz.Union

/-! # Diagram cohomology over subsets -/
@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Functor Set Function Topology

namespace OAI.NumberTheory.Transcendence.Cell.OverSet

open Betti SpaceOver

attribute [local implicit_reducible] SpaceOver.forget onSet

variable {C : Type*} [Category* C] {B : Type} [TopologicalSpace B]
    (X : Cell C) (D : C ⥤ SpaceOver B) (A : Type)
    {u v w : Set B}

section
variable [AddCommGroup A]

/-- Cochains over the whole base. -/
abbrev tot := X.CS (D ⋙ SpaceOver.forget B) A

/-- Cochains over a subset. -/
abbrev onU (u : Set B) := X.CS (D ⋙ onSet u) A

abbrev res (h : u ⊆ v) : onU X D A v ⟶ₖ onU X D A u :=
  X.natCS A (whiskerLeft D (onSetMap h))

abbrev val (u : Set B) : tot X D A ⟶ₖ onU X D A u :=
  X.natCS A (whiskerLeft D (onSetVal u))

@[simp] lemma res_refl : res X D A (Subset.refl u) = Cx.Hom.id _ :=
  natCS_id

lemma res_comp (h : u ⊆ v) (k : v ⊆ w) :
    (res X D A h).comp (res X D A k) = res X D A (h.trans k) :=
  (natCS_comp _ _).symm

lemma res_comp_val (h : u ⊆ v) :
    (res X D A h).comp (val X D A v) = val X D A u :=
  (natCS_comp _ _).symm

variable {X D A} {n : ℤ}

lemma res_res (h : u ⊆ v) (k : v ⊆ w) (x : (onU X D A w).E n) :
    (res X D A h).f n ((res X D A k).f n x) = (res X D A (h.trans k)).f n x :=
  natCS_natCS _ _ _

lemma res_val (h : u ⊆ v) (x : (tot X D A).E n) :
    (res X D A h).f n ((val X D A v).f n x) = (val X D A u).f n x :=
  natCS_natCS _ _ _

variable (X D A)

lemma res_surjective (h : u ⊆ v) : Surjective ((res X D A h).f n) :=
  natCS_surj _ (fun _ ↦ (isEmbedding_onSetMap _ h).injective)

lemma val_surjective (u : Set B) : Surjective ((val X D A u).f n) :=
  natCS_surj _ (fun _ ↦ (isEmbedding_onSetVal _ _).injective)

lemma val_univ : Bijective ((val X D A univ).f n) := by
  refine ⟨?_, val_surjective X D A univ⟩
  let f := whiskerLeft D (onSetVal univ)
  refine LeftInverse.injective (g := (X.natCS A (inv f)).f n) (fun x ↦ ?_)
  rw [show val X D A univ = X.natCS A f from rfl, natCS_natCS,
      IsIso.inv_hom_id, natCS_id]
  rfl

lemma val_univ_qiso : (val X D A univ).Qiso :=
  Cx.Hom.qiso_of_bijective _ (fun _ ↦ val_univ X D A)

lemma subsingleton_empty (n : ℤ) : Subsingleton ((onU X D A ∅).E n) := by
  refine ⟨fun _ _ ↦ coh_ext fun k q ↦ ?_⟩
  cases q with
  | negSucc _ => exact funext fun z ↦ isEmptyElim z
  | ofNat m =>
    exact eval_ext m rfl fun s ↦ (s (Classical.arbitrary _)).property.elim

lemma acyclic_empty : (onU X D A ∅).Acyclic := by
  intro i
  let := subsingleton_empty X D A i
  exact Cx.exact_iff.mpr fun x _ ↦ Subsingleton.elim (0 : (onU X D A ∅).E i) x ▸ Cx.bdry_zero

end

section
variable {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- An exhaustion of `u` by subsets induces exhaustions of the spaces over `u`. -/
lemma isUnion_res (s : ι → Set B) (mono : Monotone s) (sub : ∀ i, s i ⊆ u)
    (h : ∀ x : u, ∃ i, x ∈ interior (Subtype.val ⁻¹' s i)) :
    X.IsUnion (fun i ↦ whiskerLeft D (onSetMap (sub i)))
      (fun _ _ e ↦ whiskerLeft D (onSetMap (mono e))) := by
  refine isUnion_of_interior _ _ (fun i _ ↦ isEmbedding_onSetMap _ (sub i))
    (fun _ _ _ ↦ rfl) ?_
  intro k x
  let Y := D.obj (X.X k)
  obtain ⟨i, hi⟩ := h (Y.onSetπ u x)
  refine ⟨i, ?_⟩
  change x ∈ interior (range ((onSetMap (sub i)).app Y))
  rw [Y.range_onSetMap]
  exact preimage_interior_subset_interior_preimage (t := Subtype.val ⁻¹' s i) (Y.onSetπ u).continuous hi

lemma isUnion_val (s : ι → Set B) (mono : Monotone s)
    (h : ∀ x, ∃ i, x ∈ interior (s i)) :
    X.IsUnion (fun i ↦ whiskerLeft D (onSetVal (s i)))
      (fun _ _ e ↦ whiskerLeft D (onSetMap (mono e))) := by
  refine isUnion_of_interior _ _ (fun _ _ ↦ isEmbedding_onSetVal _ _)
    (fun _ _ _ ↦ rfl) ?_
  intro k x
  let Y := D.obj (X.X k)
  obtain ⟨i, hi⟩ := h (Y.π x)
  refine ⟨i, ?_⟩
  change x ∈ interior (range ((onSetVal (s i)).app Y))
  rw [Y.range_onSetVal]
  exact preimage_interior_subset_interior_preimage Y.π.continuous hi

end

end OAI.NumberTheory.Transcendence.Cell.OverSet
