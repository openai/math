module

public import OAI.NumberTheory.Langlands.RelA.RelABasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Relation degree inequalities

A basic bookkeeping inequality for graph recovery: for a cut and a
relation one can split the sum of their degrees into three degrees
(sum with domain, image by the relation, and intersection with kernel),
with equality before saturating. We derive it from the unsaturated
formula and the definition of `d` by supremum.

No coherence or slope hypotheses are needed.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open bip

variable (R : Arith)

/-- Degree accounting for passing a subobject through a relation. -/
theorem deg_rel {A B : R.C} (r : RelA A B) (U : Sb A) :
    R.deg r.sb.obj + R.deg U.obj =
      R.deg (r.dom ⊔ U).obj +
      (R.deg (r.push U).obj + R.deg (r.ker ⊓ U).obj) := by
  have h := R.deg_sup_add_deg_inf r.sb (fst.pull U)
  have hi := short_inl A B
  have he := (short_inr A B).epic
  rw [← Mor.pull_sup_push, R.deg_pull_of_epic he, R.deg_pull_of_epic he,
    add_assoc, add_left_comm (R.deg r.sb.obj)] at h
  have hk : inl.pull (r.sb ⊓ fst.pull U) = r.ker ⊓ U := by
    rw [Mor.pull_inf, ← Mor.seq_pull, inl_fst, Mor.aid_pull, r.ker_eq]
  rw [← hk, ← R.deg_push_of_monic hi.monic (inl.pull _), Mor.push_pull, hi.exact.range,
    r.dom_eq, r.push_eq, R.deg_push, sub_add_cancel]
  exact add_left_cancel h.symm

namespace Bundle

variable {R} (A B : R.Bundle)

/-- Compatibility of the three terms with generic fiber. -/
theorem fiber_rel {r₀ : RelA A.obj B.obj} {r : RelA A.gen B.gen}
    (h : (A.bip B).fiber r₀.sb = r.sb) (U : Sb A.obj) :
    A.fiber (r₀.dom ⊔ U) = r.dom ⊔ A.fiber U ∧
      B.fiber (r₀.push U) = r.push (A.fiber U) ∧
      A.fiber (r₀.ker ⊓ U) = r.ker ⊓ A.fiber U := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fiber_sup, r₀.dom_eq, r.dom_eq,
      (A.bip B).fiber_push, map_fst, h]
  · rw [r₀.push_eq, r.push_eq, (A.bip B).fiber_push,
      map_snd, fiber_inf, fiber_pull _ A, map_fst, h]
  · rw [fiber_inf, r₀.ker_eq, r.ker_eq, fiber_pull _ (A.bip B),
      map_inl, h]

/-- Degree accounting for passing a cut through a relation. -/
theorem d_rel_le (r : RelA A.gen B.gen) (X : A.Cut) :
    (A.bip B).d r.sb + A.d X ≤
      A.d (r.dom ⊔ X) + (B.d (r.push X) + A.d (r.ker ⊓ X)) := by
  refine d_add_le _ fun W h => ?_
  rw [add_comm]
  refine A.d_add_le fun U hu => ?_
  let r₀ := RelA.ofSb W
  have hw : r₀.sb = W := RelA.sb_ofSb _
  obtain ⟨h₁,h₂,h₃⟩ := A.fiber_rel B (r₀ := r₀) (r := r) (by rw [hw]; exact h) U
  rw [add_comm, ← EReal.coe_add, ← hw, R.deg_rel, EReal.coe_add, EReal.coe_add,
    ← hu, ← h₁, ← h₂, ← h₃]
  exact add_le_add (A.deg_le_d_fiber _) (add_le_add (B.deg_le_d_fiber _) (A.deg_le_d_fiber _))

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands

open scoped Ac

section Swap

namespace bip

variable {C : Ac} {X Y Z W : C}

/-- Exchange middle factors. -/
@[expose]
def interleaveMap : Mor (bip (bip X Y) (bip Z W)) (bip (bip X Z) (bip Y W)) :=
  lift (map fst fst) (map snd snd)

theorem interleaveMap_twice (X Y Z W : C) :
    interleaveMap ≫ₐ interleaveMap = aid (bip (bip X Y) (bip Z W)) := by
  apply bip.ext_in <;> apply bip.ext_in <;> simp [interleaveMap]

/-- Exchange middle factors. -/
@[expose]
def interleave (X Y Z W : C) :
    IsoA (bip (bip X Y) (bip Z W)) (bip (bip X Z) (bip Y W)) where
  hom := interleaveMap
  inv := interleaveMap
  hom_inv := interleaveMap_twice ..
  inv_hom := interleaveMap_twice ..

end bip

variable {C : Ac} [Abel C] {X Y Z W : C}

theorem RelA.sb_prod (R : RelA X Y) (S : RelA Z W) :
    (R.prod S).sb = (bip.interleave X Y Z W).hom.push (R.sb.prod S.sb) := by
  rw [IsoA.push_eq_pull]
  ext; simp [bip.interleave, bip.interleaveMap]

theorem Mor.asRel_bip_map (f : Mor X Y) (g : Mor Z W) :
    (bip.map f g).asRel = f.asRel.prod g.asRel := by
  ext x y
  simp
  constructor
  · rintro rfl; simp
  · rintro ⟨h,k⟩; rw [h,k,bip.pair_eta]

end Swap

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith} (A B C D : R.Bundle)

theorem map_interleave :
    ((A.bip B).bip (C.bip D)).map ((A.bip C).bip (B.bip D)) (bip.interleave _ _ _ _).hom =
      (bip.interleave _ _ _ _).hom := by
  simp [bip.interleave, bip.interleaveMap]

theorem map_bipIso_right :
    ((A.bip B).tensor C).map ((A.tensor C).bip (B.tensor C))
      ((tRight C.obj).bipIso _ _).hom = ((tRight C.gen).bipIso _ _).hom := by
  change ((A.bip B).tensor C).map ((A.tensor C).bip (B.tensor C))
    (bip.lift (bip.fst ⊗ₐ aid C.obj) (bip.snd ⊗ₐ aid C.obj)) = _
  rw [map_lift, map_tensor, map_tensor, map_fst, map_snd, map_aid]
  rfl

theorem map_bipIso_left :
    (C.tensor (A.bip B)).map ((C.tensor A).bip (C.tensor B))
      ((tLeft C.obj).bipIso _ _).hom = ((tLeft C.gen).bipIso _ _).hom := by
  change (C.tensor (A.bip B)).map ((C.tensor A).bip (C.tensor B))
    (bip.lift (aid C.obj ⊗ₐ bip.fst) (aid C.obj ⊗ₐ bip.snd)) = _
  rw [map_lift, map_tensor, map_tensor, map_fst, map_snd, map_aid]
  rfl

end ArithmeticIntersections.Arith.Bundle
end OAI.NumberTheory.Langlands
