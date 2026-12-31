module

public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
public import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Splitting into nested ranked ultralimits

Given a reindexing `r` to a flat limit, construct the exact scale-preserving
functor `r.rankedSplit C` into the nested limit.
If all reindexed rows are admissible, `r.splitHere` identifies its value
up to canonical isomorphism with the obvious reindexed representative.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame.Reindex

open scoped Ac
open Filter

open Classical in
def tryId {A : Ac} (X Y : A) : Mor X Y :=
  if h : X = Y then (IsoA.ofEq h).hom else 0

@[simp] theorem tryId_eq {A : Ac} (X : A) : tryId X X = aid X := by
  rw [tryId, dite_eq_left rfl]
  rfl

theorem tryId_isIso {A : Ac} {X Y : A} (h : X = Y) : (tryId X Y).IsIso := by
  subst h; rw [tryId_eq]; exact (IsoA.refl _).hom_isIso

theorem tryId_natural {A : Ac} {X X' Y Y' : A} {f : Mor X X'} {g : Mor Y Y'}
    (h : X = Y) (h' : X' = Y') (e : f ≍ g) :
    f ≫ₐ tryId _ _ = tryId _ _ ≫ₐ g := by
  subst h h' e
  simp

universe u v w z

variable {I : Type u} {J : I → Type v} {K : Type w}
variable {U : UFrame I} {V : ∀ i, UFrame (J i)} {W : UFrame K}
variable (r : (U.bind V).Reindex W)
variable (C : K → Ac.{z}) [∀ k, Abel (C k)] [∀ k, Measured (C k)]

local notation "D" => (fun i j => C (r (Sigma.mk i j)))
local notation "P" => (fun i => UFrame.ranked (V i) (D i))
local notation "Q" => U.ranked (fun i => ULPlan.cat (P i))
local notation "S" => UFrame.ranked (U.bind V) (fun ij => C (r ij))
local notation "R" => W.ranked C
local notation "fl" => U.rankedFlat V D
local notation "re" => r.ranked C

variable [Serre.Available.{max w z}]

def InnerOK (X : (R).cat) : Prop :=
  ∀ i, (P i).ok fun j => X.rep (r ⟨i, j⟩)

variable [Serre.Available.{max v z}] [Serre.Available.{max u v z}]

def rankedSplit : AF (R).cat (Q).cat :=
  (re).seq (U.rankedFlat_isEquiv V D).equiv.inverse

local notation "F" => r.rankedSplit C

def splitGlue : AI ((F).seq fl) re :=
  (U.rankedFlat_isEquiv V D).equiv.counit.pre re

theorem rankedSplit_scales : (F).Scales 1 :=
  ((r.ranked_scales C).of_iso (r.splitGlue C).symm).of_seq_one
    (U.rankedFlat_scales V D)

def splitIso (X : (R).cat) (Y : (Q).cat)
    (e : ∀ i j, Mor (X.rep (r ⟨i, j⟩)) ((Y.rep i).rep j))
    (he : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, (e i j).IsIso) :
    IsoA (F X) Y :=
  (U.rankedFlat_isEquiv V D).full.preimageIso (U.rankedFlat_isEquiv V D).faithful
    (((r.splitGlue C).app X).trans ((S).map_isIso (re X) (fl Y)
      (f := fun ij => e ij.1 ij.2) (U.eventually_bind.mpr he)).iso)

theorem flat_splitIso_hom (X Y e he) :
    (fl).map (r.splitIso C X Y e he).hom = ((r.splitGlue C).app X).hom ≫ₐ
      (S).map (re X) (fl Y) (fun ij => e ij.1 ij.2) :=
  AF.Full.map_preimageIso_hom ..

theorem splitIso_natural (X X' Y Y' e e' he he' f g)
    (h : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f,
      f (r ⟨i, j⟩) ≫ₐ e' i j = e i j ≫ₐ g i j) :
    (F).map ((R).map X X' f) ≫ₐ (r.splitIso C X' Y' e' he').hom =
      (r.splitIso C X Y e he).hom ≫ₐ (Q).double P Y Y' g := by
  apply (U.rankedFlat_isEquiv V D).faithful
  rw [AF.map_seq, AF.map_seq, r.flat_splitIso_hom C, r.flat_splitIso_hom C,
    U.rankedFlat_map V D, ← Mor.seq_assoc, ← AF.seq_map, (r.splitGlue C).natural,
    r.ranked_map C]
  simp only [Mor.seq_assoc]
  congr 1
  rw [← ULPlan.map_seq, ← ULPlan.map_seq]
  exact (S).map_congr_ae _ _ (U.eventually_bind.mpr h)

theorem splitIso_push (X Y e he) (s : ∀ k, Sb (X.rep k)) :
    (r.splitIso C X Y e he).hom.push ((F).sub ((R).sub X s)) =
      (Q).doubleSub P Y fun i j => (e i j).push (s (r ⟨i, j⟩)) := by
  apply (U.rankedFlat_isEquiv V D).faithful.sub_injective
  rw [(U.rankedFlat_scales V D).exact.sub_push, r.flat_splitIso_hom C,
    ← (r.rankedSplit_scales C).exact.seq_sub, Mor.seq_push, (r.splitGlue C).push_sub,
    r.ranked_sub C, U.rankedFlat_sub V D, ← ULPlan.sub_push]

@[instance_reducible]
def splitObj (X : (R).cat) (h : r.InnerOK C X) : (Q).cat :=
  (Q).obj (fun i => (P i).obj _ (h i)) (by
    have row := U.ranked_flattening V D
    rw [row.outer, ← row.row.mass]
    exact (row.flat _).mp ((S).ok_rep (re X)))

@[simp] theorem rep_splitObj (X h i j) :
    (((r.splitObj C X h).rep i).rep j) = X.rep (r ⟨i, j⟩) := rfl

def splitHere (X h) : IsoA (F X) (r.splitObj C X h) :=
  r.splitIso C _ _ (fun _ _ => aid _) (.of_forall fun _ => .of_forall fun _ =>
    (IsoA.refl _).hom_isIso)

theorem splitHere_natural (X X' h h' f) :
    (F).map ((R).map X X' f) ≫ₐ (r.splitHere C X' h').hom =
      (r.splitHere C X h).hom ≫ₐ (Q).double P _ _ (fun i j => f (r ⟨i, j⟩)) := by
  exact r.splitIso_natural C _ _ _ _ _ _ _ _ _ _
    (.of_forall fun _ => .of_forall fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm)

theorem splitHere_push (X h s) :
    (r.splitHere C X h).hom.push ((F).sub ((R).sub X s)) =
      (Q).doubleSub P (r.splitObj C X h) (fun i j => s (r ⟨i, j⟩)) := by
  rw [splitHere, r.splitIso_push C]
  simp

theorem exists_splitEq (X : (R).cat) :
    ∃ Y : (Q).cat, ∀ᶠ i in U.f, ∀ᶠ j in (V i).f,
      X.rep (r ⟨i, j⟩) = (Y.rep i).rep j := by
  obtain ⟨Y,h⟩ := (U.ranked_flattening V D).lift (re X)
  exact ⟨Y,h.mono fun _ hi => .of_forall fun j => (hi j).symm⟩

def splitEq (X : (R).cat) (Y : (Q).cat)
    (h : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, X.rep (r ⟨i, j⟩) = (Y.rep i).rep j) : IsoA (F X) Y :=
  r.splitIso C X Y (fun _ _ => tryId _ _)
    (h.mono fun _ hi => hi.mono fun _ hj => tryId_isIso hj)

theorem splitEq_natural (X X' Y Y' h h' f g)
    (e : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, f (r ⟨i, j⟩) ≍ g i j) :
    (F).map ((R).map X X' f) ≫ₐ (r.splitEq C X' Y' h').hom =
      (r.splitEq C X Y h).hom ≫ₐ (Q).double P Y Y' g := by
  refine r.splitIso_natural C _ _ _ _ _ _ _ _ _ _ ?_
  filter_upwards [h, h', e] with i hi hi' ei
  filter_upwards [hi, hi', ei] with j hj hj' ej
  exact tryId_natural hj hj' ej

theorem splitEq_push (X Y h s t)
    (e : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, s (r ⟨i, j⟩) ≍ t i j) :
    (r.splitEq C X Y h).hom.push ((F).sub ((R).sub X s)) =
      (Q).doubleSub P Y t := by
  have aux {A : Ac} [Abel A] {X Y : A} {s : Sb X} {t : Sb Y} (h : X = Y) (e : s ≍ t) :
      (tryId X Y).push s = t := by subst h e; simp
  rw [splitEq, r.splitIso_push C]
  refine (Q).sub_congr_ae Y ?_
  filter_upwards [h, e] with i hi ei
  refine (P i).sub_congr_ae _ ?_
  filter_upwards [hi, ei] with j hj ej
  exact aux hj ej

end OAI.NumberTheory.Langlands.UFrame.Reindex
