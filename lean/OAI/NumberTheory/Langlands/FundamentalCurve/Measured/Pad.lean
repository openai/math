module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Price

import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Access

/-!
# Extension by zero of tropical terms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open Trop

namespace Split
variable {C : Type*} [BooleanAlgebra C] {s l r : C}

/-- Arm indexed by a bit. -/
def arm (_ : Split s l r) : Bool → C := fun i => cond i r l

lemma arm_le (d : Split s l r) (i) : d.arm i ≤ s := by
  cases i
  · exact d.left
  · exact d.right

lemma inter (d : Split s l r) (t : C) :
    Split (s ⊓ t) (l ⊓ t) (r ⊓ t) :=
  ⟨d.disjoint.mono inf_le_left inf_le_left, by rw [← inf_sup_right,d.sup]⟩

lemma cut (d : Split s l r) {t : C} (h : t ≤ s) :
    Split t (t ⊓ l) (t ⊓ r) :=
  ⟨d.disjoint.mono inf_le_right inf_le_right, by rw [← inf_sup_left,d.sup,inf_of_le_left h]⟩

end Split

lemma split_pair {C : Type*} [BooleanAlgebra C] (t : C) :
    Split ⊤ t tᶜ := ⟨disjoint_compl_right, sup_compl_eq_top⟩

namespace Atlas

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {P : Patch R} (A : Atlas R P)
  {s l r t : P.Tile}

lemma joint (d : Split s l r) :
    Function.Bijective (fun x i => A.res (d.arm_le i) x) := by
  constructor
  · intro x y h
    exact A.res_ext d (congrFun h false) (congrFun h true)
  · intro y
    obtain ⟨x,h,g⟩ := A.glue d (y false) (y true)
    exact ⟨x,funext (fun | false => h | true => g)⟩

lemma resT_ext (d : Split s l r) {D E : Trop k (A.F s)}
    (hl : A.resT d.left D = A.resT d.left E)
    (hr : A.resT d.right D = A.resT d.right E) :
    D = E :=
  eq_of_joint (fun i => (A.res (d.arm_le i)).hom) (A.joint d).injective
    (fun | false => hl | true => hr)

lemma glueT (d : Split s l r) (L : Trop k (A.F l)) (M : Trop k (A.F r)) :
    ∃ D, A.resT d.left D = L ∧ A.resT d.right D = M := by
  obtain ⟨D,h⟩ := map_joint_surj (fun i => (A.res (d.arm_le i)).hom) (A.joint d).surjective
    (fun | false => L | true => M)
  exact ⟨D,h false,h true⟩

lemma padded : ∃ f : Trop k (A.F s) →+ Trop k (A.F ⊤),
    (∀ D, A.resT le_top (f D) = D) ∧
    (∀ D, A.resT (t := sᶜ) le_top (f D) = 0) := by
  choose f h g using fun D => A.glueT (split_pair s) D 0
  refine ⟨⟨⟨f,A.resT_ext (split_pair s) (by rw [h,map_zero]) (by rw [g,map_zero])⟩, ?_⟩,h,g⟩
  intro D E
  change f _ = f _ + f _
  exact A.resT_ext (split_pair s) (by rw [map_add,h,h,h]) (by rw [map_add,g,g,g,add_zero])

/-- Extension by zero. -/
def padT (s) : Trop k (A.F s) →+ Trop k (A.F ⊤) := A.padded.choose

lemma pad_here (D : Trop k (A.F s)) : A.resT le_top (A.padT s D) = D :=
  A.padded.choose_spec.1 D

lemma pad_compl (D : Trop k (A.F s)) : A.resT (t := sᶜ) le_top (A.padT s D) = 0 :=
  A.padded.choose_spec.2 D

lemma pad_in (h : t ≤ s) (D) : A.resT le_top (A.padT s D) = A.resT h D := by
  rw [← A.resT_resT le_top h,A.pad_here]

lemma pad_out (h : Disjoint s t) (D) : A.resT (t := t) le_top (A.padT s D) = 0 := by
  rw [← A.resT_resT le_top (le_compl_iff_disjoint_left.mpr h), A.pad_compl,map_zero]

lemma pad_split (d : Split s l r) (D) :
    A.padT s D = A.padT l (A.resT d.left D) + A.padT r (A.resT d.right D) := by
  apply A.resT_ext (split_pair s)
  · apply A.resT_ext d
    · rw [A.resT_resT,A.resT_resT,A.pad_in d.left,map_add,A.pad_here,A.pad_out d.disjoint.symm,
        add_zero]
    · rw [A.resT_resT,A.resT_resT,A.pad_in d.right,map_add,A.pad_here,A.pad_out d.disjoint,
        zero_add]
  · rw [A.pad_compl,map_add,A.pad_out (disjoint_compl_right.mono_left d.left),
      A.pad_out (disjoint_compl_right.mono_left d.right),add_zero]

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
