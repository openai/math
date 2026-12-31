module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe
public import OAI.NumberTheory.Langlands.DG.Hull

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Make

open SealCell SmallObject

attribute [local instance] DG.hasColimits_shape

namespace Make

variable [MoritaLaw] {T : DGCat.{0}} [Stable T]

lemma bake (X : Over T.bar) :
    ∃ p : Enh X.left.hull T, key X.left.ι ≫ key p = X.hom := by
  obtain ⟨p,e⟩ := (X.left.hull_trivFib T).obj_surjective (run X.hom)
  refine ⟨p,?_⟩
  rw [← key_comp, ← key_run X.hom]
  exact congrArg key e

def eval (X : Over T.bar) : Enh X.left.hull T := (bake X).choose

def unit (X : Over T.bar) : X ⟶ stage (eval X) :=
  Over.homMk (key X.left.ι) (bake X).choose_spec

lemma free (X : Over T.bar) : Free (unit X).left :=
  ⟨X.left.hull_mono,X.left.hull_morita⟩

variable (B : SealBase) (m : Seal.Mode)

def advance : SuccStruct (Over B.T.bar) where
  X₀ := stage B.eval
  succ X := (site B m).attach (stage (eval X))
  toSucc X := unit X ≫ (site B m).toAttach _

abbrev chain := (advance B m).iterationFunctor Stages

def next (j : Stages) : Leap B m ((chain B m).map (homOfLE (Order.le_succ j))) where
  cat := ((chain B m).obj j).left.hull
  eval := eval _
  unit := unit _
  free := free _
  iso := ((advance B m).iterationFunctorObjSuccIso j (not_isMax j)).symm
  step := ((advance B m).iterationFunctor_map_succ j (not_isMax j)).symm

end Make

open Make

theorem make [MoritaLaw] (B : SealBase) (m : Seal.Mode) :
    ∃ (S : DGCat.{0}) (_ : Stable S) (x : Diag B.K S) (p : Enh S B.T),
      Nonempty (Recipe B m x p) := by
  let bot : stage B.eval ≅ (chain B m).obj ⊥ :=
    ((advance B m).iterationFunctorObjBotIso Stages).symm
  let c := (advance B m).iterationCocone Stages
  let u := bot.hom ≫ c.ι.app ⊥ ≫ unit _
  exact ⟨c.pt.left.hull,inferInstance,run u.left,eval c.pt,⟨{
    F := chain B m
    start := bot
    next := next B m
    final := c
    colim := (advance B m).isColimitIterationCocone Stages
    unit := unit _
    free := free _
    gen := (key_run _).symm
  }⟩⟩

end Make

section Built

open SealCell

attribute [local instance] DG.hasColimits_shape

variable {B : SealBase} {m : Seal.Mode} {S : DGCat.{0}} [Stable S]
  {x : Diag B.K S} {p : Enh S B.T}

namespace Leap

variable {X Y : Over B.T.bar} {f : X ⟶ Y} (l : Leap B m f)

include l in
lemma built : (site B m).Built f.left Y.hom := by
  rw [← l.step]
  exact Site.Built.over_comp _ _
    (Site.Built.over_comp _ _ ((site B m).built_free _ l.free _) ((site B m).built_thick _))
    (Site.built_over_iso l.iso.symm)

def thru {U : Over B.T.bar} (g : Y ⟶ U) : stage l.eval ⟶ U :=
  (site B m).toAttach _ ≫ l.iso.hom ≫ g

lemma fac {U} (g : Y ⟶ U) : l.unit ≫ l.thru g = f ≫ g := by
  rw [thru, ← Category.assoc, ← Category.assoc, l.step]

lemma sat {U} (g : Y ⟶ U) : (site B m).Saturates (l.thru g).left U.hom := by
  refine Site.Saturates.post (k := ((site B m).toAttach _).left) (l.iso.hom ≫ g).left _ ?_
  rw [Over.w]
  exact (site B m).saturates_thick _

end Leap

namespace Recipe

variable (r : Recipe B m x p)

include r in
theorem built : (site B m).Built (key x) (key p) := by
  rw [← r.gen]
  exact Site.Built.over_comp r.start.hom (_ ≫ r.unit)
    (Site.built_over_iso r.start.symm)
    (Site.Built.over_comp (r.final.ι.app ⊥) r.unit
      ((site B m).built_over _ _ r.colim fun j _ => (r.next j).built)
      ((site B m).built_free _ r.free _))

include r in
theorem eqn : p.comp x = B.eval := by
  apply key_inj
  rw [key_comp, ← r.gen]
  exact Over.w _

def hop (j) : stage (r.next j).eval ⟶ stage p :=
  (r.next j).thru (r.final.ι.app _ ≫ r.unit)

def functor (j) : Enh (r.next j).cat S := run (r.hop j).left

lemma fac (j) : (r.next j).unit ≫ r.hop j = r.final.ι.app j ≫ r.unit := by
  rw [hop, Leap.fac, ← Category.assoc]
  exact congrArg (· ≫ r.unit) (r.final.w _)

private lemma restrict_aux {K L : Shape} {A D : DGCat.{0}}
    (i : K ⟶ A.bar) (j : A.bar ⟶ D.bar) (k : K ⟶ L) (w : L ⟶ D.bar)
    (e : i ≫ j = k ≫ w) :
    (run j).comp (run i) = GermFamily.along k (run w) := by
  apply key_inj
  rw [key_comp,key_run,key_run,key_pull,key_run,e]

lemma restrict (j) :
    (r.functor j).comp (run (r.next j).unit.left) =
      GermFamily.along (r.final.ι.app j).left (run r.unit.left) := by
  exact restrict_aux _ _ _ _ (congrArg (fun f => f.left) (r.fac j))

lemma sat (j) : (site B m).Saturates (key (r.functor j)) (key p) := by
  rw [functor,key_run]
  exact (r.next j).sat _

end Recipe

end Built

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
