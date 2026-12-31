module

public import OAI.NumberTheory.Langlands.Hyper.Pre
public import OAI.NumberTheory.Langlands.Hyper.Post
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality

/-!
# Pullback along a cocontinuous functor of sites
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}
  {V W : Coeff k C} {m : ℤ}

/-- The cocontinuity condition (as in Mathlib `Functor.IsCocontinuous`). -/
def Lifts (F : D ⥤ C) (K : GrothendieckTopology D) (J : GrothendieckTopology C) : Prop :=
  ∀ ⦃X : D⦄ ⦃S : Sieve (F.obj X)⦄, S ∈ J (F.obj X) → S.functorPullback F ∈ K X

lemma Lifts.id : Lifts (𝟭 C) J J := fun _ _ h => h

lemma Loc.restrict (h : Lifts F K J) {X : D}
    {P : ∀ ⦃Y⦄, (Y ⟶ F.obj X) → Prop} (hp : Loc J P) :
    Loc K (fun _ u => P (F.map u)) :=
  let ⟨S,hS,hp⟩ := hp
  ⟨S.functorPullback F, h hS, fun _ u hu => hp (F.map u) hu⟩

abbrev Sys.pull (F : D ⥤ C) (L : Sys k C) : Sys k D where
  obj X := L.obj (F.obj X)
  res u := L.res (F.map u)
  res_id X := by rw [F.map_id, L.res_id]
  res_comp _ _ _ := by rw [F.map_comp, L.res_comp]


abbrev Coeff.pull (F : D ⥤ C) (V : Coeff k C) : Coeff k D where
  toSys := V.toSys.pull F
  dg X := V.dg (F.obj X)
  degree_res u := V.degree_res (F.map u)
  d_res u := V.d_res (F.map u)

def Cycle.pull (F : D ⥤ C) (f : Cycle V W m) : Cycle (V.pull F) (W.pull F) m :=
  .mk (fun X => f.app (F.obj X)) (fun u => f.natural (F.map u))
    (fun _ => f.degree _) (fun _ => f.comm _)

@[simp] lemma Cycle.pull_app (f : Cycle V W m) (X) : (f.pull F).app X = f.app (F.obj X) := rfl

abbrev Res.pull (h : Lifts F K J) (R : Res J L) : Res K (L.pull F) where
  toCoeff := R.toCoeff.pull F
  ε := R.ε.pull F
  surj x := (R.surj x).restrict h
  acyclic x dx ex := (R.acyclic x dx ex).restrict h

def Res.Map.pull (h : Lifts F K J) {R S : Res J L} (a : R.Map S) :
    (R.pull h).Map (S.pull h) where
  hom := a.hom.pull F
  over _ := a.over _

namespace H

variable (h : Lifts F K J)

/-- Pullback. -/
def pull : H J L V →ₗ[k] H K (L.pull F) (V.pull F) :=
  lift (fun R _ =>
    roof (R.pull h) ∘ₗ
      { toFun := Cycle.pull F, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    (fun _ _ a _ f => roof_refine (a.pull h) (f.pull F))

lemma pull_roof (R : Res J L) (f : Cycle R.toCoeff V m) :
    pull h (roof R f) = roof (R.pull h) (f.pull F) := by erw [pull, lift_roof]; rfl

lemma pull_cls (f : Cycle (L.single 0) V m) :
    pull h (cls J f) = cls K (L := L.pull F) (f.pull F) :=
  pull_roof h (.trivial J L) f

lemma pull_post (f : Cycle V W m) (x : H J L V) :
    pull h (post f x) = post (f.pull F) (pull h x) := by
  induction x using H.induction with
  | roof => rw [post_roof, pull_roof, pull_roof, post_roof]; rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

lemma pull_pre [CharZero k] {M : Sys k C} (f : L.Hom M) (x : H J M V) :
    pull h (pre f x) = pre (L := L.pull F) (f.pull F) (pull h x) := by
  induction x using H.induction with
  | roof R _ _ =>
    obtain ⟨S,a,ha⟩ := exists_over f R
    have h' : Over (L := L.pull F) (M := M.pull F) (f.pull F) (S.pull h) (R.pull h)
        (a.pull F) := fun _ => ha _
    rw [pre_roof ha, pull_roof, pull_roof, pre_roof h']; rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

lemma pull_id (x : H J L V) : pull Lifts.id x = x := by
  induction x using H.induction with
  | roof => rw [pull_roof]; rfl
  | add _ _ hx hy => rw [map_add, hx, hy]

lemma degree_pull : (gr J L V).Degree (gr _ _ _) 0 (pull h) := by
  apply Grade.degree_zero_iff.mpr
  intro t x
  induction x using H.induction with
  | roof R _ g =>
    rw [pull_roof, homog_roof R g, homog_roof (R.pull h) (g.pull F), map_smul, pull_roof]
  | add _ _ hx hy => simp only [map_add, hx, hy]

end H

variable {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E} {G : E ⥤ D}

lemma Lifts.comp (h : Lifts F K J) (h' : Lifts G I K) : Lifts (G ⋙ F) I J :=
  fun _ _ hS => h' (h hS)

lemma H.pull_pull (h : Lifts F K J) (h' : Lifts G I K) (x : H J L V) :
    pull h' (pull h x) = pull (h.comp h') x := by
  induction x using H.induction with
  | roof => rw [pull_roof, pull_roof, pull_roof]; rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

end OAI.NumberTheory.Langlands.Hyper
