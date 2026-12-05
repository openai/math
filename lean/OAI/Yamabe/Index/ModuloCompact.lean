module
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

namespace OAI

/-!
Compact difference as a congruence on real continuous linear maps. Namespace `Yamabe.Index.CompactDifference`,
notation `≈ₖ` scoped to `Yamabe.Index`.

This small API is convenient for diagram chases modulo compact operators,
e.g. carrying information on principal symbols into the Fredholm calculations.
The definition deliberately unfolds to `IsCompactOperator` at the CLM difference.
Use `change` at API boundaries to avoid coercion-inference problems.

```
open Yamabe.Index
-- given hA : A ≈ₖ A', hB : B ≈ₖ B'
calc
  _ = A ∘L B ∘L C := ...
  _ ≈ₖ A' ∘L B' ∘L C := hA.comp (hB.pre _)
  _ = _ := ...
```
-/

public section

open ContinuousLinearMap

namespace Yamabe.Index

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

@[expose] def CompactDifference (a b : X →L[ℝ] Y) : Prop := IsCompactOperator (a - b : X →L[ℝ] Y)

scoped infix:50 " ≈ₖ " => CompactDifference

namespace CompactDifference

variable {a b c d : X →L[ℝ] Y}

theorem isCompact_sub (h : a ≈ₖ b) : IsCompactOperator (a - b : X →L[ℝ] Y) := h

theorem zero_iff : a ≈ₖ 0 ↔ IsCompactOperator a := by
  rw [CompactDifference, sub_zero]

theorem isCompact (h : a ≈ₖ 0) : IsCompactOperator a := zero_iff.mp h

@[refl, simp] theorem rfl (a : X →L[ℝ] Y) : a ≈ₖ a := by
  rw [CompactDifference, sub_self]
  exact isCompactOperator_zero

theorem of_eq (h : a = b) : a ≈ₖ b := h ▸ CompactDifference.rfl a

@[symm] theorem symm (h : a ≈ₖ b) : b ≈ₖ a := by
  rw [CompactDifference, ← neg_sub]
  exact h.isCompact_sub.neg

theorem trans (h : a ≈ₖ b) (h' : b ≈ₖ c) : a ≈ₖ c := by
  rw [CompactDifference, ← sub_add_sub_cancel a b c]
  exact h.isCompact_sub.add h'.isCompact_sub

instance : Trans (α := X →L[ℝ] Y) CompactDifference CompactDifference CompactDifference where
  trans h k := h.trans k

@[gcongr] theorem add (h : a ≈ₖ b) (k : c ≈ₖ d) : a + c ≈ₖ b + d := by
  rw [CompactDifference, add_sub_add_comm]
  exact h.isCompact_sub.add k.isCompact_sub

@[gcongr] theorem neg (h : a ≈ₖ b) : -a ≈ₖ -b := by
  rw [CompactDifference, neg_sub_neg]
  exact h.symm

@[gcongr] theorem sub (h : a ≈ₖ b) (k : c ≈ₖ d) : a - c ≈ₖ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

@[gcongr] theorem smul (h : a ≈ₖ b) (r : ℝ) : r • a ≈ₖ r • b := by
  rw [CompactDifference, ← smul_sub]
  exact h.isCompact_sub.smul _

theorem post (h : a ≈ₖ b) (g : Y →L[ℝ] Z) : g ∘L a ≈ₖ g ∘L b := by
  rw [CompactDifference, ← comp_sub]
  exact h.isCompact_sub.clm_comp _

theorem pre (h : a ≈ₖ b) (g : Z →L[ℝ] X) : a ∘L g ≈ₖ b ∘L g :=
  h.isCompact_sub.comp_clm _

@[gcongr] theorem comp (h : a ≈ₖ b) {e f : Z →L[ℝ] X} (k : e ≈ₖ f) : a ∘L e ≈ₖ b ∘L f :=
  (h.pre _).trans (k.post _)

@[gcongr] protected theorem prod (h : a ≈ₖ b) {e f : X →L[ℝ] Z} (k : e ≈ₖ f) :
    a.prod e ≈ₖ b.prod f := by
  have aux (j : X →L[ℝ] Y) (t : X →L[ℝ] Z) :
      j.prod t = inl ℝ Y Z ∘L j + inr ℝ Y Z ∘L t := by ext <;> simp
  rw [aux, aux]
  exact (h.post _).add (k.post _)

@[gcongr] protected theorem coprod (h : a ≈ₖ b) {e f : Z →L[ℝ] Y} (k : e ≈ₖ f) :
    a.coprod e ≈ₖ b.coprod f := by
  have aux (j : X →L[ℝ] Y) (t : Z →L[ℝ] Y) :
      j.coprod t = j ∘L fst ℝ X Z + t ∘L snd ℝ X Z := by ext <;> simp
  rw [aux, aux]
  exact (h.pre (fst ℝ X Z)).add (k.pre (snd ℝ X Z))

@[gcongr] protected theorem prodMap (h : a ≈ₖ b) {e f : Z →L[ℝ] W} (k : e ≈ₖ f) :
    a.prodMap e ≈ₖ b.prodMap f :=
  (h.pre (fst ℝ X Z)).prod (k.pre (snd ℝ X Z))

theorem of_fst_snd {e f : X →L[ℝ] (Y × Z)}
    (h : fst ℝ Y Z ∘L e ≈ₖ fst ℝ Y Z ∘L f)
    (k : snd ℝ Y Z ∘L e ≈ₖ snd ℝ Y Z ∘L f) : e ≈ₖ f := by
  have aux (j : X →L[ℝ] (Y × Z)) :
      (fst ℝ Y Z ∘L j).prod (snd ℝ Y Z ∘L j) = j := by ext <;> simp
  simpa only [aux] using h.prod k

theorem of_inl_inr {e f : (X × Y) →L[ℝ] Z}
    (h : e ∘L inl ℝ X Y ≈ₖ f ∘L inl ℝ X Y)
    (k : e ∘L inr ℝ X Y ≈ₖ f ∘L inr ℝ X Y) : e ≈ₖ f := by
  have aux (j : (X × Y) →L[ℝ] Z) :
      (j ∘L inl ℝ X Y).coprod (j ∘L inr ℝ X Y) = j := by
    ext <;> simp
  simpa only [aux] using h.coprod k

theorem of_locallyCompact_dom [LocallyCompactSpace X] : a ≈ₖ b :=
  isCompactOperator_of_locallyCompactSpace_rng _

theorem of_locallyCompact_cod [LocallyCompactSpace Y] : a ≈ₖ b :=
  isCompactOperator_of_locallyCompactSpace_dom _

protected theorem codRestrict (h : a ≈ₖ b) {V : Submodule ℝ Y} (hV : IsClosed (V : Set Y))
    (ha : ∀ x, a x ∈ V) (hb : ∀ x, b x ∈ V) :
    a.codRestrict V ha ≈ₖ b.codRestrict V hb :=
  h.isCompact_sub.codRestrict (fun x => V.sub_mem (ha x) (hb x)) hV

theorem of_subtype {V : Submodule ℝ Y} (hV : IsClosed (V : Set Y))
    {e f : X →L[ℝ] V} (h : V.subtypeL ∘L e ≈ₖ V.subtypeL ∘L f) : e ≈ₖ f :=
  h.codRestrict hV (fun x => (e x).property) (fun x => (f x).property)

theorem pre_cancel (e : Z ≃L[ℝ] X)
    (h : a ∘L e.toContinuousLinearMap ≈ₖ b ∘L e.toContinuousLinearMap) : a ≈ₖ b := calc
  a = (a ∘L e.toContinuousLinearMap) ∘L e.symm.toContinuousLinearMap := by ext; simp
  _ ≈ₖ (b ∘L e.toContinuousLinearMap) ∘L e.symm.toContinuousLinearMap := h.pre _
  _ = b := by ext; simp

theorem post_cancel (e : Y ≃L[ℝ] Z) (h : (e : Y →L[ℝ] Z) ∘L a ≈ₖ (e : Y →L[ℝ] Z) ∘L b) :
    a ≈ₖ b := calc
  a = e.symm.toContinuousLinearMap ∘L e.toContinuousLinearMap ∘L a := by ext; simp
  _ ≈ₖ e.symm.toContinuousLinearMap ∘L e.toContinuousLinearMap ∘L b := h.post _
  _ = b := by ext; simp

end CompactDifference
end Yamabe.Index

end

end OAI
