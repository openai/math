module

import Mathlib.Algebra.AlgebraicCard

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NAlgebraic
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NReversal
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NProductPD
public import OAI.NumberTheory.Transcendence.Groups.Quiver.Linear
public import OAI.NumberTheory.Transcendence.Geo.Point.Countable

/-! # The tensor quiver of smooth projectives -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back.Dense

open Betti Function

open Groups LinTensorQuiver

abbrev V := SP × ℤ
abbrev M (v : V) := v.1.H ℂ v.2

inductive Arr : (v w : V) → (M v →ₗ[ℂ] M w) → Prop where
  | pull {X Y : SP} (i : ℤ) (f : X.alg ⟶ Y.alg) : Arr (Y,i) (X,i) (pb f)
  | cup {X : SP} {L : X.H ℚ 2} (h : Hyper L) {i j : ℤ} (d : 2+i = j) :
      Arr (X,i) (X,j) (cupH d (cx L))

def Q : LinTensorQuiver M where
  arr := Arr
  unit := (base,0)
  prod v w := (v.1.prod w.1,v.2+w.2)
  cross _ _ := box rfl

variable {X Y Z : SP} {i j k : ℤ}

lemma pull_hom (f : X.alg ⟶ Y.alg) : Q.Hom (Y,i) (X,i) (pb f) :=
  fun _ hg => hg _ _ _ (Arr.pull ..)

lemma cup_hom {L : X.H ℚ 2} (h : Hyper L) (d : 2+i = j) :
    Q.Hom (X,i) (X,j) (cupH d (cx L)) :=
  fun _ hg => hg _ _ _ (Arr.cup h d)

lemma unit_cross [Kit] (d : 0+i = j) (x : base.H ℂ 0) :
    Q.Hom (X,i) (base.prod X,j) (box d x) := by
  obtain rfl : j = i := by omega
  intro g hg y
  obtain ⟨a,rfl⟩ := h0 x
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, one_box, one_box, pull_hom _ g hg]

lemma natural (u v w : V) (a) (h : Q.arr v w a) :
    ∃ f, Q.Hom (Q.prod u v) (Q.prod u w) f ∧
      ∀ x y, f (Q.cross u v x y) = Q.cross u w x (a y) := by
  obtain ⟨Z,k⟩ := u
  cases h with
  | pull i f =>
    refine ⟨_,pull_hom (bimap (𝟙 Z.alg) f), ?_⟩
    intro x y
    change pb _ (box rfl x y) = box rfl x (pb f y)
    rw [pb_bimap,pb_id]
  | @cup X L h i j d =>
    have e : 2+(k+i) = k+j := by omega
    refine ⟨_,cup_hom (h.pull (Z.snd X)) e, ?_⟩
    intro x y
    change cupH e _ (box rfl x y) = box rfl x _
    rw [cx_pb,cup_right_box (by simp) d rfl rfl]

lemma symm_cross {a b : ℤ} (d : i+j=a) (e : j+i=b) :
    ∃ f, Q.Hom (X.prod Y,a) (Y.prod X,b) f ∧
      ∀ x y, f (box d x y) = box e y x := by
  obtain rfl : a=b := by omega
  refine ⟨Cx.sign (j*i) • pb (duo (Y.snd X) (Y.fst X)), fun g hg z => ?_,
    fun x y => ?_⟩
  · rw [LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply, pull_hom _ g hg]
  · rw [LinearMap.smul_apply,pb_duo,box_eq]
    exact (cupH_comm ..).symm

lemma assoc_cross {a b : ℤ} (d : i+(j+k)=a) (e : i+j+k=b) :
    ∃ f, Q.Hom (X.prod (Y.prod Z),a) ((X.prod Y).prod Z,b) f ∧
      ∀ x y z, f (box d x (box rfl y z)) = box e (box rfl x y) z := by
  obtain rfl : a=b := by omega
  refine ⟨_,pull_hom (duo ((X.prod Y).fst Z ≫ X.fst Y)
    (duo ((X.prod Y).fst Z ≫ X.snd Y) ((X.prod Y).snd Z))), fun x y z => ?_⟩
  rw [pb_duo, pb_duo, pb_comp, pb_comp, box_eq e, box_eq, pb_cup, cupH_assoc _ rfl]

lemma countable_cover : ∃ s : Set V, s.Countable ∧
    ∀ v, ∃ w ∈ s, ∃ f, Q.Hom v w f ∧ Injective f := by
  have : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)
  let code (X : SP) := toSkeleton X.alg
  choose R hR using (fun x : Set.range code => x.2)
  refine ⟨Set.range (fun p : Set.range code × ℤ => (R p.1, p.2)), Set.countable_range _, ?_⟩
  rintro ⟨X,i⟩
  let x := Set.rangeFactorization code X
  have e := congrArg (fromSkeleton _).obj (hR x)
  let f := (fromSkeletonToSkeletonIso (R x).alg).symm ≪≫ eqToIso e ≪≫
    fromSkeletonToSkeletonIso X.alg
  refine ⟨(R x,i), ⟨(x,i),rfl⟩, _, pull_hom f.hom, ?_⟩
  refine LeftInverse.injective (g := pb f.inv) (fun z => ?_)
  rw [← pb_comp, f.inv_hom_id, pb_id]

def act (g : Ops M) (X : SP) (i : ℤ) : X.H ℂ i →ₗ[ℂ] X.H ℂ i := g (X,i)

lemma act_pull {g} (hg : Q.IsOp g) (f : X.alg ⟶ Y.alg) (x : Y.H ℂ i) :
    act g X i (pb f x) = pb f (act g Y i x) :=
  pull_hom f g hg x

lemma act_hyper {g} (hg : Q.IsOp g) {L : X.H ℚ 2} (hl : Hyper L)
    (d : 2+i=j) (x : X.H ℂ i) :
    act g X j (cupH d (cx L) x) = cupH d (cx L) (act g X i x) :=
  cup_hom hl d g hg x

lemma act_pw {g} (hg : Q.IsOp g) {L : X.H ℚ 2} (hl : Hyper L)
    (n : ℕ) (d : n*2+i=j) (x : X.H ℂ i) :
    act g X j (pw (cx L) n d x) = pw (cx L) n d (act g X i x) := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j=i := by omega
    rw [pw_zero,pw_zero]
  | succ n ih => rw [pw_succ _ _ _ rfl, act_hyper hg hl, ih, ← pw_succ _ _ d]

variable {g : Ops M} (hg : Q.IsTensor g)
include hg

lemma tensor_unit (X : SP) : act g X 0 (one X) = one X := by
  have h : act g base 0 (one base) = one base := hg.unit _
  rw [← pb_one X.toBase, act_pull hg.op, h]

lemma tensor_box (d : i+j=k) (x : X.H ℂ i) (y : Y.H ℂ j) :
    act g (X.prod Y) k (box d x y) = box d (act g X i x) (act g Y j y) := by
  subst k; exact hg.cross (X,i) (Y,j) x y

lemma tensor_cup (d : i+j=k) (x : X.H ℂ i) (y : X.H ℂ j) :
    act g X k (cupH d x y) = cupH d (act g X i x) (act g X j y) := by
  have h := act_pull hg.op (duo (𝟙 X.alg) (𝟙 X.alg)) (box d x y)
  rwa [pb_duo,pb_id,pb_id,tensor_box hg,pb_duo,pb_id,pb_id] at h

variable [Kit]

lemma tensor_proj (ι : Type) [Finite ι] [Nonempty ι] (x : (projectiveSpace ι).H ℂ 2) :
    act g (projectiveSpace ι) 2 x = x := by
  induction x using (bc _ _).inductionOn with
  | add _ _ a b => rw [map_add,a,b]
  | smul _ _ a => rw [map_smul,a]
  | tmul x =>
    have h : Hyper x := ⟨ι,_,_,𝟙 _,x,(pb_id x).symm⟩
    simpa only [tensor_unit hg, cup_one] using act_hyper hg.op h (add_zero _) (one _)

lemma tensor_top (x : X.H ℂ (2*X.dim)) : act g X _ x = x := by
  obtain ⟨L,p⟩ := pol_exists (emb_exists X).some
  obtain ⟨r,rfl⟩ := (pol_hl p).cx'.top_span x
  rw [map_smul, act_pw hg.op (Hyper.of_polarity p), tensor_unit hg]

lemma tensor_bijective (X : SP) (i : ℤ) : Bijective (act g X i) := by
  have := finiteC X i
  suffices Injective (act g X i) from ⟨this, LinearMap.surjective_of_injective this⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine pdC (add_sub_cancel i _) (fun y => ?_)
  rw [← tensor_top hg (cupH _ x y), tensor_cup hg, hx, map_zero]; rfl

def asOp (hg : Q.IsTensor g) : Op where
  act X i := LinearEquiv.ofBijective _ (tensor_bijective hg X i)
  chi := 1
  pull _ _ f := act_pull hg.op f
  cup _ := tensor_cup hg
  hyperplane ι _ _ x := by rw [Units.val_one,inv_one,one_smul]; exact tensor_proj hg _ _

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back.Dense
