module

public import OAI.NumberTheory.Transcendence.Lefschetz.Over
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
import Mathlib.Order.Zorn

/-! # Local vanishing, via excision

We use Zorn's lemma to choose a primitive on a maximal open subset.
Our local assumptions allow the extension of such a primitive over
any further sufficiently small open set by excision and an elementary
lifting argument.
-/

open CategoryTheory Set Function

noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Cell.OverSet

open Betti SpaceOver

universe v u

variable {C : Type u} [Category.{v} C] {B : Type} [TopologicalSpace B]
    (X : Cell C) (D : C ⥤ SpaceOver B) (A : Type) [AddCommGroup A]
    {n : ℤ}

/-- Excision, in a weak form we use here. -/
@[expose] public def LocalExcise : Prop :=
  ∀ (s t : Set B), IsOpen s → IsOpen t → ∀ n : ℤ,
    Subsingleton ((Cx.fiber (res X D A (inter_subset_right (s := s) (t := t)))).H n) →
    Subsingleton ((Cx.fiber (res X D A (subset_union_left (s := s) (t := t)))).H n)

variable {X D A}

private lemma lift {P Q : Cx} (f : P ⟶ₖ Q)
    (hf : Surjective (f.f (n - 1 - 1))) (h : Subsingleton ((Cx.fiber f).H n))
    {x : P.E n} (hx : P.Cycle x)
    (y : Q.E (n - 1)) (hy : Q.d (sub_add_cancel _ _) y = f.f n x) :
    ∃ z : P.E (n - 1), P.d (sub_add_cancel _ _) z = x ∧ f.f _ z = y := by
  have bd := Cx.exact_iff.mp h (Cx.fiber.mk x y)
    ((Cx.fiber.cycle_mk ..).mpr ⟨hx, hy.symm⟩)
  obtain ⟨w, hw⟩ := bd
  have h₁ := congrArg Cx.fiber.fst hw
  have h₂ := congrArg Cx.fiber.snd hw
  rw [Cx.fiber.fst_d, Cx.fiber.fst_mk] at h₁
  rw [Cx.fiber.snd_d, Cx.fiber.snd_mk] at h₂
  obtain ⟨u, hu⟩ := hf (Cx.fiber.snd w)
  refine ⟨Cx.fiber.fst w - P.d (sub_add_cancel _ _) u, ?_, ?_⟩
  · simp [h₁]
  · rw [map_sub, ← f.comm, hu]
    exact h₂

private structure Prim (x : (tot X D A).E n) : Type where
  u : Set B
  op : IsOpen u
  y : (onU X D A u).E (n - 1)
  eq : (onU X D A u).d (sub_add_cancel _ _) y = (val X D A u).f n x

variable {x : (tot X D A).E n}

private instance : Preorder (Prim x) where
  le p q := ∃ h : p.u ⊆ q.u, (res X D A h).f _ q.y = p.y
  le_refl _ := ⟨Subset.refl _, by rw [res_refl]; rfl⟩
  le_trans _ _ _ := by
    rintro ⟨h, e⟩ ⟨h', e'⟩
    exact ⟨h.trans h', by rw [← e, ← e', res_res]⟩

private lemma Prim.maximal (x : (tot X D A).E n) : ∃ p : Prim x, IsMax p := by
  have : Nonempty (Prim x) :=
    ⟨⟨∅, isOpen_empty, 0, (subsingleton_empty X D A _).elim _ _⟩⟩
  apply zorn_le_nonempty
  intro I chain ne
  let : Nonempty I := ne.to_subtype
  let : IsDirectedOrder I := chain.directedOn.isDirectedOrder
  let u (i : I) := i.val.u
  have mono : Monotone u := fun _ _ h ↦ h.choose
  have sub (i) : u i ⊆ ⋃ j, u j := subset_iUnion _ i
  have cover (b : ↥(⋃ i, u i)) : ∃ i, b ∈ interior (Subtype.val ⁻¹' u i) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp b.property
    exact ⟨i, (i.val.op.preimage continuous_subtype_val).interior_eq.symm ▸ hi⟩
  have h := isUnion_res X D u mono sub cover
  obtain ⟨z, hz⟩ := h.natCS_glue (fun i ↦ i.val.y) (fun _ _ hij ↦ hij.choose_spec)
  have eq (i) : (res X D A (sub i)).f _ z = i.val.y := hz i
  refine ⟨⟨⋃ i, u i, isOpen_iUnion (fun i ↦ i.val.op), z, ?_⟩,
    fun p hp ↦ ⟨sub ⟨p, hp⟩, eq ⟨p, hp⟩⟩⟩
  refine h.natCS_ext fun i ↦ ?_
  change (res X D A (sub i)).f _ _ = (res X D A (sub i)).f _ _
  rw [res_val, ← Cx.Hom.comm, eq, i.val.eq]

private lemma Prim.extend (exc : LocalExcise X D A)
    (p : Prim x) (hx : (tot X D A).Cycle x) (t : Set B) (ot : IsOpen t)
    (ht : Subsingleton ((onU X D A t).H n))
    (hi : Subsingleton ((onU X D A (p.u ∩ t)).H (n - 1))) :
    ∃ q : Prim x, p ≤ q ∧ t ⊆ q.u := by
  have h := exc _ _ p.op ot n (Cx.zero_of_exact_zero
    ((Cx.fiber.les (res X D A inter_subset_right)).left (sub_add_cancel n 1)) hi ht)
  obtain ⟨z, hz, ez⟩ := lift _ (res_surjective X D A _) h
    (hx.map (val X D A (p.u ∪ t))) p.y (by rw [res_val]; exact p.eq)
  exact ⟨⟨p.u ∪ t, p.op.union ot, z, hz⟩, ⟨subset_union_left, ez⟩, subset_union_right⟩

public lemma vanish_of_local (exc : LocalExcise X D A)
    (h : ∀ b, ∃ t, b ∈ t ∧ IsOpen t ∧ Subsingleton ((onU X D A t).H n) ∧
      ∀ s, s ⊆ t → IsOpen s → Subsingleton ((onU X D A s).H (n - 1))) :
    Subsingleton ((tot X D A).H n) := by
  refine Cx.exact_iff.mpr fun x hx ↦ ?_
  obtain ⟨p, hp⟩ := Prim.maximal x
  have e : p.u = univ := eq_univ_of_forall fun b ↦ by
    obtain ⟨t, hb, ot, ht, hs⟩ := h b
    obtain ⟨q, le, sub⟩ := p.extend exc hx t ot ht
      (hs _ inter_subset_right (p.op.inter ot))
    exact (hp le).choose (sub hb)
  rcases p with ⟨u, _op, y, eq⟩
  change u = univ at e
  subst u
  obtain ⟨z, rfl⟩ := val_surjective X D A _ y
  rw [Cx.Hom.comm] at eq
  exact ⟨z, (val_univ X D A).1 eq⟩

end Cell.OverSet
end OAI.NumberTheory.Transcendence
