module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Bound
import OAI.NumberTheory.Langlands.WeightMonodromy.Transit.Conjugate

/-!
# The Jordan-field bound works with any maximal torus

Plug `bound_all` into `Degree.jordanFieldBound`: its existential `Bound`
implies the same inequality simultaneously for all maximal tori.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Transit

set_option autoImplicit false

open Module Langlands LAG Langlands.WeightMonodromy Degree

section Weyl

open Subgroup
variable {G : Type} [Group G]

theorem weyl_card (T : Subgroup G) :
    Nat.card (Weyl T) = (centralizer (T : Set G)).relIndex (normalizer T) := by
  rw [relIndex, ← normalizerMonoidHom_ker, index_ker]

theorem weyl_card_map (T : Subgroup G) (f : G ≃* G) :
    Nat.card (Weyl (T.map f.toMonoidHom)) = Nat.card (Weyl T) := by
  have h : (centralizer T).map f.toMonoidHom = centralizer (T.map f.toMonoidHom) := by
    refine le_antisymm (map_centralizer_le_centralizer_image _ _) ?_
    intro x hx
    refine mem_map_equiv.mpr (fun y hy => f.injective ?_)
    rw [map_mul, map_mul, f.apply_symm_apply]
    exact hx _ ⟨y, hy, rfl⟩
  rw [weyl_card, weyl_card, ← map_equiv_normalizer_eq, ← h]
  exact relIndex_map_map_of_injective _ _ f.injective

end Weyl

open GM

/-- Upgrade `prop:labels-field` to an arbitrary maximal torus. -/
theorem bound_all {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    {n : Type} [Fintype n] [DecidableEq n] {b : Basis n (QpBar p) X} {d : ℕ}
    (h : Bound X b d) {T} (ht : Maximal (Torus (taut (connected X b))) T) :
    d * Nat.card (Weyl T) ≤ (r T).factorial *
      X.dim.factorial ^ (Nat.card (Classes (comps X b)) - 1) := by
  obtain ⟨S, hs, -, hb⟩ := h
  have : Affine (QpBar p) (connected X b) :=
    (zClosed_idComp zClosed_zClosureGroup).affine
  obtain ⟨g, rfl⟩ := conjugate (taut_faithful _) (taut_algebraic _)
    (zIrred_univ_subtype_iff.mpr zIrred_idComp) hs ht
  rw [weyl_card_map, r, (transport hs.1 g).2]
  exact hb
