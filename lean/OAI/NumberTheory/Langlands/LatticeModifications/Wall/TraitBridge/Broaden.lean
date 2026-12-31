module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Wharf.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Adjoining perturbation parameters as a farm
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed

namespace Broaden

open Langlands

variable {M : Model O T} {m : ℕ} (s : M.Slack N m)

abbrev base (M : Model O T) : Job R.toGround :=
  ⟨M.farm.job.space ×ₛ S.inputs,prod.fst .. ≫ M.farm.job.t⟩

abbrev q (_s : M.Slack N m) : (base M).space ⟶ S.inputs :=
  gust T N M.jobLift m

abbrev first := loft (X := base M) O.level (q s)

abbrev second := loft (X := first s) O.level (Reframe.src .. ≫ q s)

def tgt : (first s).space ⟶ (base M).space :=
  prod.lift s.drift (Reframe.src .. ≫ prod.snd ..)

lemma over {A} (a : (first s).space A) :
    M.map.app ((tgt s).app a).1 = O.lift _ _ (M.map.app a.src.1) a.fits
      (T.allowed_nudge N m _ _) :=
  s.over ..

lemma t {A} (a : (first s).space A) :
    M.flexBase.app ((tgt s).app a).1 = M.flexBase.app a.src.1 := by
  erw [Model.flexBase,comp_app,over,O.t_lift]
  rfl

lemma inputs {A} (a : (first s).space A) :
    (q s).app ((tgt s).app a) = (q s).app a.src :=
  congrArg (T.nudge N m · a.src.2) (t s a)

def play : (second s).space ⟶ (first s).space where
  app v := ⟨(tgt s).app v.src,v.actor, by rw [inputs]; exact v.fits⟩
  naturality _ _ := Reframe.Arrow.ext ((tgt s).naturality ..) rfl

def blend : (second s).space ⟶ (first s).space where
  app v := ⟨v.src.src,v.actor * v.src.actor,v.fits.mul v.src.fits⟩
  naturality _ _ := Reframe.Arrow.ext rfl (map_mul ..).symm

lemma sq {A} (v : (second s).space A) :
    M.map.app ((tgt s).app ((blend s).app v)).1 =
      M.map.app ((tgt s).app ((play s).app v)).1 := by
  rw [over,over]
  exact (O.lift_mul _ _ _ _ v.fits v.src.fits _).trans
    (O.lift_congr (inputs s v.src).symm rfl (over s v.src).symm)

/-- Conditions from a normal model. -/
structure Supports (M : Model O T) : Prop where
  valid : M.Valid
  clean : M.farm.job.Clean

variable [LandAPI S] [ChartedAPI R.k] (h : Supports M)
include h

omit [ChartedAPI R.k] in
lemma clean : (base M).Clean := by
  obtain ⟨a,b,c⟩ := LandAPI.wind (S := S) h.clean.charted
  exact ⟨a,c h.clean.normal,Job.dense_up _ h.clean.dense b⟩

lemma action :
    blend s ≫ tgt s ≫ prod.fst .. = play s ≫ tgt s ≫ prod.fst .. := by
  have a : (first s).Clean := lofty _ (clean h) _
  have b : (second s).Clean := lofty _ a _
  refine h.valid.crisp.grip.unique (X := second s) ⟨b.charted.reduced,b.dense⟩
    ?_ rfl (hom_ext fun _ v => (sq s v).symm)
  apply Job.away_of_t
  exact hom_ext fun _ v => t s ((blend s).app v)

lemma unit : Reframe.unit .. ≫ tgt s ≫ prod.fst .. = prod.fst .. := by
  have a := clean h
  refine h.valid.crisp.grip.unique (X := base M) ⟨a.charted.reduced,a.dense⟩
    (Job.away_of_t _ _ _ rfl) ?_ rfl
  apply hom_ext
  intro A x
  exact (over s _).trans (O.lift_one ..)

def act : Reframe O.level (q s) where
  act a x e := (tgt s).app ⟨x,a,e⟩
  app_act _ _ _ := inputs s _
  map_act _ _ _ _ := ((tgt s).naturality ..).symm
  act_one x := Prod.ext (congrArg (·.app x) (unit s h)) rfl
  act_mul a b x ha hb := Prod.ext (congrArg (·.app ⟨⟨x,b,hb⟩,a,ha⟩) (action s h)) rfl

def special (M : Model O T) : Special O where
  space := M.special.space ×ₛ S.inputs
  map := prod.fst .. ≫ M.special.map
  input := prod.fst .. ≫ M.special.input
  act := {
    act := fun a x e => (M.special.act.act a x.1 e,x.2)
    app_act := fun _ _ _ => rfl
    map_act := fun _ _ _ _ => Prod.ext (M.special.act.map_act ..) rfl
    act_one := fun _ => Prod.ext (M.special.act.act_one _) rfl
    act_mul := fun _ _ _ ha hb => Prod.ext (M.special.act.act_mul _ _ _ ha hb) rfl }
  equivariant := Reframe.equivariant_mk (fun _ => M.special.equivariant.inputs _)
    (fun _ _ _ => M.special.equivariant.act ..)

def incl (M : Model O T) : (special M).space ⟶ (base M).space :=
  prod.lift (prod.fst .. ≫ M.spIncl) (prod.snd ..)

lemma incl_eqv : (special M).act.Equivariant (act s h) (incl M) := by
  refine Reframe.equivariant_mk ?_ ?_
  · intro A x
    change T.nudge N m (M.flexBase.app (M.spIncl.app x.1)) x.2 = _
    rw [Wharf.zero,T.nudge_at_zero]; rfl
  · intro A a x e
    exact Prod.ext ((M.equivariant_spIncl.act a x.1 e).trans
      (s.specialize _ _ _ _ (Wharf.zero _)).symm) rfl

def farm : Farm O :=
  ⟨_,(act s h).gd, (base M).t,fun a => t s a,special M,incl M,
    fun x => Wharf.zero x.1,(incl_eqv s h).map⟩

lemma mild : M.farm.Climate :=
  Model.climate h.clean h.valid.layer

lemma climate : (farm s h).Climate := by
  have d := mild h
  have c := clean h
  let B := farm s h
  let f : B.space ⟶ M.farm.space := prod.fst ..
  let g : B.special.space ⟶ M.farm.special.space := prod.fst ..
  have p : IsPullback B.spIncl g f M.farm.spIncl := by
    refine isPullback_of_app rfl ?_ ?_
    · intro _ _ _ e k
      have v := congrArg Prod.snd e
      exact Prod.ext k v
    · intro _ x y e
      exact ⟨(y,x.2),Prod.ext e.symm rfl,rfl⟩
  have i := d.closed.base p.flip
  refine ⟨c,LandAPI.fresh (act s h),LandAPI.normal _ c.charted c.normal,
    (LandAPI.wind d.sp).1,i,?_,?_⟩
  · change Set.range (ptMap B.spIncl) = _
    rw [p.range_ptMap,d.range,← QC.Sec.zeroSet_pull]
    rfl
  change B.Mirrors
  intro W _ u x e
  have t : IsPullback B.gdSp.arr _ _ B.spIncl :=
    (incl_eqv s h).cart_of_level rfl
  obtain ⟨a,g,r⟩ := t.exists_lift u x e.symm
  refine ⟨a,r,?_,?_⟩
  · rw [← g]
    exact hom_ext fun _ _ => (B.gdSp.tgt _).symm
  · intro Z v b eqn
    have := t.mono_fst_of_mono i.mono
    rw [← cancel_mono B.gdSp.arr,eqn,Category.assoc,g]

end Broaden
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
