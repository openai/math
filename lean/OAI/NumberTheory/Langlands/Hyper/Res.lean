module

public import OAI.NumberTheory.Langlands.Hyper.Coeff
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Local resolutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

/-- Holds on a covering sieve. -/
def Loc (J : GrothendieckTopology C) {X : C} (P : ∀ ⦃Y : C⦄, (Y ⟶ X) → Prop) : Prop :=
  ∃ S ∈ J X, ∀ ⦃Y⦄ (f : Y ⟶ X), S f → P f

namespace Loc

variable {X : C} {P Q : ∀ ⦃Y : C⦄, (Y ⟶ X) → Prop}

lemma all (h : ∀ ⦃Y⦄ (f : Y ⟶ X), P f) : Loc J P :=
  ⟨⊤, J.top_mem _, fun _ f _ => h f⟩

lemma mono (hp : Loc J P) (h : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → Q f) : Loc J Q :=
  let ⟨S,hS,hp⟩ := hp; ⟨S,hS,fun _ f hf => h f (hp f hf)⟩

lemma and (hp : Loc J P) (hq : Loc J Q) : Loc J (fun _ f => P f ∧ Q f) :=
  let ⟨S,hS,hp⟩ := hp; let ⟨T,hT,hq⟩ := hq
  ⟨S ⊓ T, J.intersection_covering hS hT, fun _ f hf => ⟨hp f hf.1, hq f hf.2⟩⟩


lemma pull (hp : Loc J P) {Y} (f : Y ⟶ X) : Loc J (fun _ g => P (g ≫ f)) :=
  let ⟨S,hS,hp⟩ := hp
  ⟨S.pullback f, J.pullback_stable f hS, fun _ g hg => hp (g ≫ f) hg⟩

lemma bind (hp : Loc J P) (h : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → Loc J (fun _ g => Q (g ≫ f))) :
    Loc J Q := by
  let T : Sieve X :=
    { arrows := fun {Y} f => ∀ ⦃Z⦄ (g : Z ⟶ Y), Q (g ≫ f)
      downward_closed := fun {Y Z f} hf g W i => by simpa using hf (i ≫ g) }
  obtain ⟨S,hS,hp⟩ := hp
  refine ⟨T, J.transitive hS T ?_, fun _ f hf => ?_⟩
  · intro Y f hf
    obtain ⟨R,hR,hq⟩ := h f (hp f hf)
    apply J.superset_covering _ hR
    intro _ g hg _ i
    simpa using hq _ (R.downward_closed hg i)
  · simpa using hf (𝟙 _)

end Loc

/-- A complex resolving L, i.e. with a local quasi-isomorphism (isomorphism on associated
cohomology sheaves) to L placed in degree zero. -/
structure Res (J : GrothendieckTopology C) (L : Sys k C) extends Coeff k C where
  ε : Cycle toCoeff (L.single 0) 0
  surj {X} (x : L.obj X) : Loc J fun Y f =>
    ∃ y : obj Y, (dg Y).d y = 0 ∧ ε.app Y y = L.res f x
  acyclic {X} (x : obj X) : (dg X).d x = 0 → ε.app X x = 0 →
    Loc J fun Y f => ∃ y : obj Y, (dg Y).d y = res f x

namespace Res

variable (R : Res J L)

@[simp] lemma ε_d {X} (x : R.obj X) : R.ε.app X ((R.dg X).d x) = 0 := (R.ε.comm X x).symm

lemma ε_res {X Y} (f : Y ⟶ X) (x) : R.ε.app Y (R.res f x) = L.res f (R.ε.app X x) :=
  (R.ε.natural f x).symm

lemma fill {X} (x : R.obj X) (hd : (R.dg X).d x = 0) (hε : R.ε.app X x = 0) :
    Loc J fun Y f => ∃ y, (R.dg Y).d y = R.res f x ∧ R.ε.app Y y = 0 := by
  refine (R.acyclic x hd hε).bind ?_
  rintro Y f ⟨y, hy⟩
  refine (R.surj (R.ε.app Y y)).mono ?_
  rintro Z g ⟨z,hz,e⟩
  exact ⟨R.res g y - z, by simp [hz, R.d_res, hy], by rw [map_sub, ε_res, e, sub_self]⟩

abbrev trivial (J : GrothendieckTopology C) (L : Sys k C) : Res J L where
  toCoeff := L.single 0
  ε := .id _
  surj _ := .all fun _ _ => ⟨_, rfl, rfl⟩
  acyclic x _ hx := by
    change x = 0 at hx
    exact .all fun _ _ => ⟨0, by simp [hx]⟩

/-- Refinement from one resolution to another. -/
structure Map (R S : Res J L) where
  hom : Cycle R.toCoeff S.toCoeff 0
  over (X : C) (x) : S.ε.app X (hom.app X x) = R.ε.app X x

def Map.id : R.Map R where
  hom := .id _
  over _ _ := rfl

variable {R} {S T : Res J L}

def Map.comp (a : S.Map T) (b : R.Map S) : R.Map T where
  hom := a.hom.pre b.hom
  over X x := (a.over X _).trans (b.over X x)

def terminal (R : Res J L) : R.Map (trivial J L) where
  hom := R.ε
  over _ _ := rfl

end Res

end OAI.NumberTheory.Langlands.Hyper
