module

public import OAI.NumberTheory.Langlands.LocalRecipe.Tail
public import OAI.NumberTheory.Langlands.WindowLemmas
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Prefix product in local limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable (R : LocalRecipe U C)


theorem Moderate.star {R : LocalRecipe U C} {x y : ∀ i, C i} (hx : R.Moderate x) (hy : R.Moderate y) :
    R.Moderate (fun i => x i ⋆ₒ y i) := by
  refine ⟨?_, hx.2.of_product hy.2 fun _ _ => profile_star ..⟩
  obtain ⟨d,h⟩ := hy.1
  exact ⟨d,h.mono fun _ h => h.star_left _⟩

variable [Serre.Available.{max u v}]

omit [Serre.Available] in
private theorem left_inverts {A B : Ac} [Abel A] [Abel B] [Measured B]
    (S : Serre A) {F : AF A B} (e : F.LeftExact)
    (n : ∀ X, S.null X → IsZeroA (F X))
    (m : ∀ ⦃X Y : A⦄ ⦃f : Mor X Y⦄, f.Epic → len B (F Y) ≤ len B (F X)) :
    F.Inverts S.Weak := by
  intro X Y f hf
  have mono : (F.map f).Monic :=
    (e f.exact_ker f.ker.incl_monic).1.monic_iff.mpr ((n _ hf.1).eq_from _)
  have epi : (F.map f.range.incl).Epic :=
    (e f.range.short.exact f.range.incl_monic).1.epic_iff.mpr ((n _ hf.2).eq_to _)
  have h : len B (F X) = len B (F Y) :=
    le_antisymm ((len B).monic_le mono) (((len B).epic_le epi).trans (m f.factor_epic))
  rw [(len_faithful B).isIso_iff, (len B).rk_monic mono, h]
  exact ⟨rfl,rfl⟩


omit [Serre.Available] in
theorem star_mul :
    letI : ∀ i, SemTensor (C i) := fun _ => StarTensor.alt
    R.plan.full.MulClosed := by
  suffices h : ∀ (x y : ∀ i, C i), R.Moderate x → R.Moderate y →
      R.Moderate (fun i => x i ⋆ₒ y i) by
    let : ∀ i, SemTensor (C i) := fun _ => StarTensor.alt
    constructor
    intro x y hx hy
    exact h x y hx hy
  exact fun _ _ => Moderate.star

omit [Serre.Available] in
@[instance_reducible] def seqStar : StarTensor R.plan.Seq where
  alt := by
    haveI h := R.star_mul
    letI : ∀ i, SemTensor (C i) := fun _ => StarTensor.alt
    exact inferInstance

attribute [local instance] seqStar

theorem sLeft_q (X : R.plan.Seq) : ((sLeft X).seq R.plan.q).LeftExact := by
  intro Y Z W f g e m
  let im {Y Z} (f : Mor Y Z) i :=
    R.plan.eval i X ◁ₛ (R.plan.eval i).map f
  have h (i) : ExactA (im f i) (im g i) ∧ (im f i).Monic :=
    WindowTensor.leftExact _ ((R.plan.eval_exact i).map_exact e) ((R.plan.eval_exact i).map_monic m)
  let ob V := R.plan.q (X ⋆ₒ V)
  constructor
  · change ExactA (R.plan.map (ob Y) (ob Z) (im f)) (R.plan.map (ob Z) (ob W) (im g))
    apply ULPlan.map_exact
    exact Eventually.of_forall fun i => (h i).1
  · change (R.plan.map (ob Y) (ob Z) (im f)).Monic
    apply ULPlan.map_monic
    exact Eventually.of_forall fun i => (h i).2

theorem star_monoidal :
    @ULPlan.Monoidal _ _ _ _ R.plan (fun _ => StarTensor.alt) R.star_mul := by
  refine @ULPlan.Monoidal.mk _ _ _ _ R.plan (fun _ => StarTensor.alt) R.star_mul ?_
  intro X Y Z f w
  rw [← R.plan.quo.map_isIso_iff]
  refine left_inverts R.plan.negligible (R.sLeft_q X) ?_ ?_ w
  · intro Y h
    apply R.zero_of_product (R.plan.q X) (R.plan.q Y)
    · intro i e t
      exact profile_star e (R.plan.eval i X) (R.plan.eval i Y) t
    · exact (R.plan.quo.null_iff_isZero _).mp h
  · intro Y Z f h
    rw [← one_mul (len R.cat ((sLeft X).seq R.plan.q Y))]
    apply R.len_le_mul
    refine Eventually.of_forall fun i => Eventually.of_forall fun e t => ?_
    change (evlen e).profile ((R.plan.eval i X) ⋆ₒ R.plan.eval i Z) t ≤
      1 * (evlen e).profile ((R.plan.eval i X) ⋆ₒ R.plan.eval i Y) t
    rw [one_mul, profile_star, profile_star]
    exact mul_le_mul_of_nonneg_left ((evlen e).profile_epic
      ((R.plan.eval_exact i).map_epic h) t) ((evlen e).profile_nonneg _ _)

instance : StarTensor R.plan.cat where
  alt := @ULPlan.instSemTensorCat _ _ _ _ R.plan (fun _ => StarTensor.alt) R.star_mul _ R.star_monoidal

variable (X X' Y Y' Z : R.cat)

@[simp] theorem rep_star (i : I) :
    (X ⋆ₒ Y).rep i = X.rep i ⋆ₒ Y.rep i := rfl

theorem map_star (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    R.plan.map (X ⋆ₒ Y) (X' ⋆ₒ Y') (fun i => f i ⋆ₐ g i) =
      R.plan.map X X' f ⋆ₐ R.plan.map Y Y' g :=
  @ULPlan.map_tensor _ _ _ _ R.plan _ (fun _ => StarTensor.alt) R.star_mul R.star_monoidal X X' Y Y' f g

theorem map_swl (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    R.plan.map (X ⋆ₒ Y) (X ⋆ₒ Y') (fun i => X.rep i ◁ₛ g i) =
      X ◁ₛ R.plan.map Y Y' g :=
  R.map_star X X Y Y' (fun i => aid (X.rep i)) g

theorem map_swr (f : ∀ i, Mor (X.rep i) (X'.rep i)) :
    R.plan.map (X ⋆ₒ Y) (X' ⋆ₒ Y) (fun i => f i ▷ₛ Y.rep i) =
      R.plan.map X X' f ▷ₛ Y :=
  R.map_star X X' Y Y f (fun i => aid (Y.rep i))

theorem map_sAssoc_hom :
    R.plan.map ((X ⋆ₒ Y) ⋆ₒ Z) (X ⋆ₒ (Y ⋆ₒ Z))
      (fun i => (sAssoc (X.rep i) (Y.rep i) (Z.rep i)).hom) = (sAssoc X Y Z).hom := rfl

theorem map_sAssoc_inv :
    R.plan.map (X ⋆ₒ (Y ⋆ₒ Z)) ((X ⋆ₒ Y) ⋆ₒ Z)
      (fun i => (sAssoc (X.rep i) (Y.rep i) (Z.rep i)).inv) = (sAssoc X Y Z).inv := rfl

theorem map_sBraid_hom :
    R.plan.map (X ⋆ₒ Y) (Y ⋆ₒ X)
      (fun i => (sBraid (X.rep i) (Y.rep i)).hom) = (sBraid X Y).hom := rfl

theorem map_sBraid_inv :
    R.plan.map (Y ⋆ₒ X) (X ⋆ₒ Y)
      (fun i => (sBraid (X.rep i) (Y.rep i)).inv) = (sBraid X Y).inv := rfl

theorem sLeft_leftExact : (sLeft X).LeftExact := by
  rw [R.plan.quo.leftExact_iff]
  intro Y Z W f g e m
  have eq {Y Z : R.plan.Seq} (f : Mor Y Z) :
      (R.plan.q.seq (sLeft X)).map f =
        ((sLeft (R.plan.repr X)).seq R.plan.q).map f :=
    (R.map_swl X (R.plan.q Y) (R.plan.q Z) (fun i => (R.plan.eval i).map f)).symm
  erw [eq f, eq g]
  exact R.sLeft_q _ e m

end OAI.NumberTheory.Langlands.LocalRecipe
