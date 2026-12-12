module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.DA.AffineLocal
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Probe

/-!
# Computing maps from finite motives into presheaf complexes

Interface to the big category of effective motives used in
the K-theory calculations.

`probe A` is to be big DA Hom from A to the presheaf complex shifted.
We need probes with:

* contravariant additive functoriality in the geometric motive;
* natural class map from raw cell cohomology;
* on affine-local presheaves, raw computation for affine cells;
* finite refinement formula;
* on cell Yoneda presheaves: geometric motives Hom.

`HasSystems` is for assembly.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open DAgm

local notation "CA" k:arg => Cell (SmFT k)
set_option quotPrecheck false in
local notation "PS" k:arg => ((SmFT k)ᵒᵖ ⥤ Cx.{0})

structure System (k : Type) [Field k] where
  probe (A : CA k) : Probe (SmFT k)ᵒᵖ

  pull {A B : CA k} (f : (Q k).obj A ⟶ (Q k).obj B) (P : PS k) (i : ℤ) :
    (probe B).H P i →+ (probe A).H P i
  pull_id (A : CA k) (P i) : pull (𝟙 ((Q k).obj A)) P i = .id _
  pull_comp {A B C : CA k} (f : (Q k).obj A ⟶ (Q k).obj B)
      (g : (Q k).obj B ⟶ (Q k).obj C) (P i) :
    pull (f ≫ g) P i = (pull f P i).comp (pull g P i)
  pull_add {A B : CA k} (f g : (Q k).obj A ⟶ (Q k).obj B) (P i) :
    pull (f + g) P i = pull f P i + pull g P i
  pull_map {A B : CA k} (f : (Q k).obj A ⟶ (Q k).obj B)
      {P P' : PS k} (g : P ⟶ P') (i) (x) :
    pull f P' i ((probe B).map g i x) = (probe A).map g i (pull f P i x)

  cl (A : CA k) (P : PS k) (i : ℤ) : (A.coh P).H i →+ (probe A).H P i
  pull_cl {A B : CA k} (f : A ⟶ B) (P i x) :
    pull ((Q k).map f) P i (cl B P i x) = cl A P i ((Cell.pull P f).H i x)
  map_cl (A : CA k) {P P' : PS k} (f : P ⟶ P') (i x) :
    (probe A).map f i (cl A P i x) = cl A P' i ((A.cohTrans f).H i x)

  represented (A B : CA k) :
    Bijective (fun f : (Q k).obj A ⟶ (Q k).obj B =>
      pull f B.yoneda 0 (cl B B.yoneda 0 B.yonedaUnit))
  etale {P : PS k} (h : IsEtaleZero P) (A) :
    (probe A).Null P
  local_bijective {P : PS k} (h : IsAffineLocal P) {A : CA k} (a : A.AllAffine) (i) :
    Bijective (cl A P i)
  raw {A : CA k} {P : PS k} {i} (x : (probe A).H P i) :
    ∃ (B : CA k) (f : B ⟶ A), W k f ∧ ∃ y, cl B P i y = pull ((Q k).map f) P i x
  zero {A : CA k} {P : PS k} {i} (x : (A.coh P).H i) (h : cl A P i x = 0) :
    ∃ (B : CA k) (f : B ⟶ A), W k f ∧ (Cell.pull P f).H i x = 0

class HasSystems : Prop where
  ne (k : Type) [Field k] : Nonempty (System k)

namespace System

attribute [simp] pull_id pull_add

variable {k : Type} [Field k] {A B C : CA k} (S : System k)
local notation "q" => Functor.obj (Q k)

lemma pull_comp_apply (f : q A ⟶ q B) (g : q B ⟶ q C) (P i x) :
    S.pull (f ≫ g) P i x = S.pull f P i (S.pull g P i x) := by
  rw [pull_comp]; rfl

def pullAdd (A B) (P i) :
    (q A ⟶ q B) →+ (S.probe B).H P i →+ (S.probe A).H P i :=
  AddMonoidHom.mk' (S.pull · P i) (fun _ _ => S.pull_add ..)

@[simp] lemma pull_zero (A B) (P i) : S.pull (0 : q A ⟶ q B) P i = 0 :=
  (S.pullAdd _ _ P i).map_zero

@[simp] lemma pull_neg (f : q A ⟶ q B) (P i) :
    S.pull (-f) P i = -S.pull f P i :=
  (S.pullAdd _ _ P i).map_neg f

@[simp] lemma pull_sub (f g : q A ⟶ q B) (P i) :
    S.pull (f - g) P i = S.pull f P i - S.pull g P i :=
  (S.pullAdd _ _ P i).map_sub f g

@[simp] lemma pull_smul (r : ℚ) (f : q A ⟶ q B) (P i) :
    S.pull (r • f) P i = r • S.pull f P i :=
  map_rat_smul (S.pullAdd _ _ P i) r f

lemma pull_sum {T : Type*} (t : Finset T) (f : T → (q A ⟶ q B)) (P i) :
    S.pull (∑ a ∈ t, f a) P i = ∑ a ∈ t, S.pull (f a) P i :=
  map_sum (S.pullAdd _ _ P i) ..

lemma pull_iso (f : q A ⟶ q B) [IsIso f] (P i) : Bijective (S.pull f P i) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨S.pull (inv f) P i, ?_, ?_⟩ <;>
    intro x <;> simp [← pull_comp_apply]

lemma pull_w {f : A ⟶ B} (hf : W k f) (P i) : Bijective (S.pull ((Q k).map f) P i) :=
  have := (iso_Q_iff _).mpr hf
  S.pull_iso ..

lemma cl_eq_iff {P : PS k} {i} (x y : (A.coh P).H i) :
    S.cl A P i x = S.cl A P i y ↔
      ∃ (B : CA k) (f : B ⟶ A), W k f ∧
        (Cell.pull P f).H i x = (Cell.pull P f).H i y := by
  constructor
  · intro h
    obtain ⟨B,f,hf,e⟩ := S.zero (x - y) (by rw [map_sub, h, sub_self])
    exact ⟨B,f,hf,sub_eq_zero.mp (by rw [← map_sub, e])⟩
  · rintro ⟨_,f,hf,e⟩
    apply (S.pull_w hf P i).1
    rw [pull_cl, pull_cl, e]

def rep (A B) : (q A ⟶ q B) ≃+ (S.probe A).H B.yoneda 0 :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f => S.pull f B.yoneda 0 (S.cl _ _ 0 B.yonedaUnit)) (by simp))
    (S.represented A B)

lemma rep_apply (f : q A ⟶ q B) :
    S.rep A B f = S.pull f _ 0 (S.cl _ _ 0 B.yonedaUnit) := rfl

lemma rep_map (f : A ⟶ B) :
    S.rep A B ((Q k).map f) =
      S.cl _ _ 0 (Cell.yonedaCl (Cell.yonedaMap f)) := by
  rw [rep_apply, pull_cl, Cell.pull_yonedaUnit]

lemma rep_comp (f : q A ⟶ q B) (g : q B ⟶ q C) :
    S.rep A C (f ≫ g) = S.pull f _ 0 (S.rep B C g) := by
  rw [rep_apply, pull_comp_apply, rep_apply]

lemma map_rep (f : q A ⟶ q B) {P : PS k} (g : B.yoneda ⟶ P) :
    (S.probe A).map g 0 (S.rep A B f) =
      S.pull f _ 0 (S.cl _ _ 0 (Cell.yonedaCl g)) := by
  rw [rep_apply, ← pull_map, map_cl, Cell.cohTrans_yonedaUnit]

lemma rep_post (f : q A ⟶ q B) (g : B ⟶ C) :
    S.rep A C (f ≫ (Q k).map g) = (S.probe A).map (Cell.yonedaMap g) 0 (S.rep A B f) := by
  rw [map_rep, rep_comp, rep_map]

end System

end OAI.NumberTheory.Transcendence.MixedTate.DAK
