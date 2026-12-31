module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Packet

/-! Lifting-predicate comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

private lemma span_iff {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A ≃ₗ[ℝ] B) {P : Set A} {Q : Set B}
    (h : ∀ x, x ∈ P ↔ f x ∈ Q) (x : A) :
    x ∈ Submodule.span ℝ P ↔ f x ∈ Submodule.span ℝ Q := by
  have p : P = f ⁻¹' Q := Set.ext h
  have q : f.toLinearMap '' P = Q := p ▸ Set.image_preimage_eq _ f.surjective
  rw [← q, ← Submodule.map_span]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨y,h,e⟩
    exact f.injective e ▸ h

lemma visit_locally {e : Retag k l} {D : Display l} [IsSite D] {X : (e.site D).Test}
    {P : ∀ ⦃Z⦄, (Z ⟶ X) → Prop} {Q : ∀ ⦃W⦄, (W ⟶ (e.visit D).obj X) → Prop}
    (h : ∀ Z (f : Z ⟶ X), P f ↔ Q ((e.visit D).map f)) :
    Locally X P ↔ Locally _ Q := by
  rw [← (e.visit_reindex D).locally]
  exact ⟨fun p => p.mono fun _ _ => (h ..).mp, fun q => q.mono fun _ _ => (h ..).mpr⟩

open HeckeLFunctions Lift

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool} (t : Tune e neg)
  {D : Display l} [IsSite D] {P : Type} [AddCommGroup P] [Module ℝ P]
  (U : Setup D P) (X : (e.site D).Test)

local notation "U₀" => e.setup U
local notation "Y" => View.obj (e.visit D) X
local notation "d" => U.dec Y
variable [Lattice P]

section Rename
variable [HaveOmega k] [HaveOmega l]

def left : VAt (U₀).ext.T X ≃ₗ[ℝ] VAt U.ext.T Y :=
  t.transposeT d

lemma left_res {Z} (f : Z ⟶ X) (x) :
    t.left U Z (resm (U₀).ext.T f x) = resm U.ext.T ((e.visit D).map f) (t.left U X x) :=
  t.transposeT_natural ((U₀).family.hom f) x
end Rename

def right : VAt (U₀).ext.D X ≃ₗ[ℝ] VAt U.ext.D Y :=
  transposeD e d

lemma right_res {Z} (f : Z ⟶ X) (x) :
    right U Z (resm (U₀).ext.D f x) = resm U.ext.D ((e.visit D).map f) (right U X x) :=
  transposeD_natural e ((U₀).family.hom f) x

variable [HaveOmega k] [HaveOmega l]

lemma span (x p y) :
    ((x,p),y) ∈ (U₀).span X ↔ ((t.left U X x,p),right U X y) ∈ U.span Y :=
  span_iff (((t.left U X).prodCongr (.refl ℝ P)).prodCongr (right U X))
    (fun _ => t.gen ..) _

lemma presented (x p y) :
    (U₀).ext.Presented x p y ↔ U.ext.Presented (t.left U X x) p (right U X y) := by
  change (∀ Z (f : Z ⟶ X), ((resm (U₀).ext.T f x,p), resm (U₀).ext.D f y) ∈ (U₀).span Z) ↔
    ∀ W (g : W ⟶ Y), ((resm U.ext.T g (t.left U X x),p), resm U.ext.D g (right U X y)) ∈ U.span W
  refine all_of (e.visit_reindex D).obj.2 fun _ => all_of (e.visit_reindex D).map.2 fun _ => ?_
  rw [t.span, left_res, right_res]

theorem lifted (x p y) :
    (U₀).ext.Lifted x p y ↔ U.ext.Lifted (t.left U X x) p (right U X y) := by
  unfold Extension.Lifted
  refine visit_locally fun Z f => ?_
  rw [t.presented, left_res, right_res]

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
