module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkPt
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod

/-! # H¹ relative to a marking -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence

namespace Betti

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X]

lemma cohom_vanish_discrete (A : Type) [AddCommGroup A] {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (cohom A X i) := by
  have hm : IsHomeomorph (fun x : Σ _ : X, Unit => x.1) := by
    exact ⟨continuous_of_discreteTopology, fun _ _ => isOpen_discrete _,
      by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl, fun x => ⟨⟨x,()⟩, rfl⟩⟩
  have := cohom_subsingleton_unit (A := A) hi
  exact (bijective_pull_H_of_sigma A (fun x : X => .const Unit x) hm i).1.subsingleton

def discreteVal (R : Type) [Ring R] {I : Type} (e : I ≃ X) :
    cohom R X 0 ≃ₗ[R] (I → R) :=
  .ofBijective
    { toFun := fun c i => value (e i) c
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    ⟨by
      intro a b h
      exact value_ext (fun x => by obtain ⟨i,rfl⟩ := e.surjective x; exact congrFun h i), by
      intro f
      have h (x y : X) (j : Joined x y) : x = y := by
        obtain ⟨p⟩ := j
        exact (isPreconnected_range p.continuous).subsingleton ⟨_,p.source⟩ ⟨_,p.target⟩
      obtain ⟨a,ha⟩ := exists_value (f ∘ e.symm) (fun x y j => by rw [h x y j])
      refine ⟨a, funext (fun i => ?_)⟩
      exact (ha _).trans (congrArg f (e.symm_apply_apply i))⟩

end Betti

namespace Cell
open SFT Betti
variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R]
  {X Y A B : SFT S}

abbrev forgetB (i : ℤ) (d : A ⟶ X) :
    (pair d).HB s R i →ₗ[R] (single X).HB s R i :=
  pullB s R i (inCone (singleMap d))

lemma forgetB_pairMap (i : ℤ)
    {d : A ⟶ X} {e : B ⟶ Y} {a : A ⟶ B} {b : X ⟶ Y}
    (w : a ≫ e = d ≫ b) (c) :
    forgetB s R i d (pullB s R i (pairMap _ _ _ _ w) c) =
      pullB s R i (singleMap b) (forgetB s R i e c) := by
  rw [forgetB, ← pullS_comp_apply, pairMap, inCone_coneMap, pullS_comp_apply]

lemma surjective_forgetB (d : A ⟶ X) [DiscreteTopology (A.pt s)]
    {i : ℤ} (hi : i ≠ 0) :
    Surjective (forgetB s R i d) := by
  have := cohom_vanish_discrete (X := A.pt s) R hi
  have := (singleB s R i A).injective.subsingleton
  intro x
  exact (exact_pullS_pullS _ _ (singleMap d) i x).mp (Subsingleton.elim ..)

variable {I J : Type} [Finite I] [Finite J]

def markB (I : Type) [Finite I] :
    (single (markObj S I)).HB s R 0 ≃ₗ[R] (I → R) :=
  (singleB s R 0 _).trans (discreteVal R (markPt s I))

lemma markB_at (x) (i : I) :
    markB s R I x i = value (markPt s I i) (singleB s R 0 _ x) := rfl

lemma pull_markIn (x) (i : I) :
    pullB s R 0 (singleMap (markIn S i)) x = unitB s R (markB s R I x i) := by
  apply (singleB s R 0 _).injective
  rw [singleB_pullB, singleB_unitB]
  apply value_ext
  intro y
  rw [value_constClass, markB_at, markPt_apply, basePt_unique y]
  exact value_pull ((markIn S i).an s) _ _

lemma markB_reindex (r : I → J) (x) :
    markB s R I (pullB s R 0 (singleMap (markReindex S r)) x) =
      markB s R J x ∘ r := by
  funext i
  apply (unitB s R).injective
  rw [Function.comp_apply, ← pull_markIn, ← pull_markIn, ← pullS_comp_apply,
    ← singleMap_comp, markIn_reindex]

variable (d : markObj S I ⟶ X)

def markδ :
    (I → R) →ₗ[R] (pair d).HB s R 1 :=
  δB s R (singleMap d) (zero_add 1) ∘ₗ (markB s R I).symm

lemma exact_markδ_forgetB : Exact (markδ s R d) (forgetB s R 1 d) := by
  intro x
  rw [forgetB, exact_δS_pullS _ _ _ (zero_add 1)]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨markB s R I y, congrArg (δB s R (singleMap d) (zero_add 1))
      ((markB s R I).symm_apply_apply y)⟩
  · rintro ⟨f, rfl⟩; exact ⟨_, rfl⟩

lemma markδ_const (r : R) :
    markδ s R d (fun _ => r) = 0 := by
  apply (exact_pullS_δS _ _ (singleMap d) (zero_add 1) _).mpr
  refine ⟨(singleB s R 0 X).symm (constClass _ r), ?_⟩
  apply (markB s R I).injective
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  funext i
  rw [markB_at, singleB_pullB, LinearEquiv.apply_symm_apply]
  exact (value_pull _ _ _).trans (value_constClass ..)

lemma markδ_eq_zero [PathConnectedSpace (X.pt s)] (f : I → R) :
    markδ s R d f = 0 ↔ ∃ r, f = fun _ => r := by
  refine ⟨fun h => ?_, by rintro ⟨r,rfl⟩; exact markδ_const ..⟩
  obtain ⟨x,hx⟩ := (exact_pullS_δS _ _ (singleMap d) (zero_add 1) _).mp h
  obtain ⟨r,hr⟩ := constClass_bijective.surjective (singleB s R 0 X x)
  refine ⟨r, ?_⟩
  rw [LinearEquiv.coe_coe] at hx
  rw [← (markB s R I).apply_symm_apply f, ← hx]
  funext i
  rw [markB_at, singleB_pullB, ← hr]
  exact (value_pull _ _ _).trans (value_constClass ..)

lemma bijective_forgetB_mark [Subsingleton I] :
    Bijective (forgetB s R 1 d) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x h => ?_), surjective_forgetB _ _ _ one_ne_zero⟩
  obtain ⟨f, rfl⟩ := (exact_markδ_forgetB _ _ _ x).mp h
  have h : ∃ r, f = fun _ => r := by
    cases isEmpty_or_nonempty I with
    | inl _ => exact ⟨0, funext (isEmptyElim)⟩
    | inr a =>
      obtain ⟨i⟩ := a
      exact ⟨f i, funext (fun _ => congrArg f (Subsingleton.elim ..))⟩
  obtain ⟨r,rfl⟩ := h
  exact markδ_const ..

lemma pull_markδ {e : markObj S J ⟶ Y} {a : markObj S I ⟶ markObj S J} {b : X ⟶ Y}
    (w : a ≫ e = d ≫ b) {r : I → J} (hr : markReindex S r = a) (f : J → R) :
    pullB s R 1 (pairMap _ _ _ _ w) (markδ s R e f) =
      markδ s R d (f ∘ r) := by
  subst a
  rw [markδ, LinearMap.comp_apply, pairMap, ← δS_pullS, markδ, LinearMap.comp_apply]
  refine congrArg (δB s R _ _) ?_
  apply (markB s R I).injective
  rw [markB_reindex, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma injective_pull_mark [PathConnectedSpace (X.pt s)] {e : markObj S J ⟶ Y}
    {a : markObj S I ⟶ markObj S J} {b : X ⟶ Y}
    (w : a ≫ e = d ≫ b) {r : I → J} (hr : markReindex S r = a)
    (hit : Surjective r) (hi : Injective (pullB s R 1 (singleMap b))) :
    Injective (pullB s R 1 (pairMap _ _ _ _ w)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : forgetB s R 1 e x = 0 := by
    apply hi
    rw [← forgetB_pairMap s R _ w, hx, map_zero, map_zero]
  obtain ⟨f, rfl⟩ := (exact_markδ_forgetB _ _ _ x).mp h
  rw [pull_markδ _ _ _ _ hr, markδ_eq_zero] at hx
  obtain ⟨c,hc⟩ := hx
  have : f = fun _ => c := by
    funext i; obtain ⟨j,rfl⟩ := hit i; exact congrFun hc j
  rw [this, markδ_const]

lemma surjective_pull_mark {e : markObj S J ⟶ Y}
    {a : markObj S I ⟶ markObj S J} {b : X ⟶ Y}
    (w : a ≫ e = d ≫ b) {r : I → J} (hr : markReindex S r = a)
    (inj : Injective r) (hs : Surjective (pullB s R 1 (singleMap b))) :
    Surjective (pullB s R 1 (pairMap _ _ _ _ w)) := by
  intro x
  obtain ⟨y,hy⟩ := hs (forgetB s R 1 d x)
  obtain ⟨z,rfl⟩ := surjective_forgetB s R e one_ne_zero y
  rw [← forgetB_pairMap s R _ w, ← sub_eq_zero, ← map_sub,
    exact_markδ_forgetB] at hy
  obtain ⟨f,hf⟩ := hy
  refine ⟨z - markδ s R e (extend r f 0), ?_⟩
  have : (extend r f 0) ∘ r = f := funext (inj.extend_apply _ _)
  rw [map_sub, pull_markδ _ _ _ _ hr, this, hf, sub_sub_cancel]

end Cell
end OAI.NumberTheory.Transcendence
