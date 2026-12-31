module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Landfall

/-!
# Compatibility with motion and special fibers
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed ThinPatch

variable {b : TraitPoint S} {Y : Relative O b.backdrop} {Z : Landing Y}
variable {M : Model O T} (w : Wharf Y M)

namespace Wharf

open Langlands

abbrev arrJob (Y : Relative O b.backdrop) : Job R.toGround :=
  ⟨_,Y.gd.src ≫ Y.t⟩

section
variable [IsPerfect R.p R.line] [ChartDimAPI R.k] [LandAPI S]

include w in
lemma thin (hb : b.Admissible) (p : Y.Projective) (v : M.Valid) (inps : Charted S.inputs) :
    (arrJob Y).Thin := by
  have flat := LandAPI.flat Y.act
  have r := w.landing.setup hb
  have pl := r.dom (plot v.charted)
  have := pl.perfect
  constructor
  · let j : Y.gd.arr ⟶ Reframe.arrows O.level (𝟙 S.inputs) :=
      { app := fun a => ⟨Y.input.app a.src,a.actor,a.fits⟩
        naturality := fun _ _ => Reframe.Arrow.ext (Y.input.naturality ..) rfl }
    have sq : IsPullback Y.gd.src j Y.input (Reframe.src ..) := by
      refine isPullback_of_app rfl ?_ ?_
      · intro _ _ _ e h
        have a := congrArg Reframe.Arrow.actor h
        exact Reframe.Arrow.ext e a
      rintro _ y ⟨_,a,h⟩ rfl
      exact ⟨⟨y,a,h⟩,rfl,rfl⟩
    have := inps.isPerfect R.p
    have := (loft_space O.level inps (𝟙 _)).1.isPerfect R.p
    have := sq.isPerfect R.p
    exact (pl.of_rep flat.representable).reduced
  · change Dense (locus (((dial R).over Y.t).over Y.gd.src))
    rw [locus_over]
    refine ((mesh v.charted).of_rep r.aff.representable).dense_punctured ?_ flat
    rw [show Y.t = w.leg ≫ M.flexBase from w.landing.sq.w]
    change Dense (locus (w.landing.param.over w.leg))
    rw [locus_over,w.landing.preimage_locus]
    exact p.dense

end

lemma t {A} (y : Y.space A) :
    M.flexBase.app (w.leg.app y) = Y.t.app y :=
  (w.landing.sq.w_app y).symm

variable {e : b.backdrop.base ⟶ S.inputs} (h : Matches b.backdrop T N e)

include h in
lemma tag {A} (y : Y.space A) :
    Y.input.app y = T.adjust N (M.flexBase.app (w.leg.app y)) (e.app (Y.base.app y)) := by
  rw [w.t]
  exact (Y.equivariant.inputs y).symm.trans (h _)

include h in
lemma motion (g : M.jobLift.Grip) (s : (arrJob Y).Thin) (u : M.FlexLift N)
    {A} (y : Y.space A) (a : S.Actor O.level A) (ha : a.Fits (Y.input.app y)) :
    w.leg.app (Y.act.act a y ha) =
      u.lift (w.leg.app y) (e.app (Y.base.app y)) a (w.tag h y ▸ ha) := by
  let f : Y.gd.arr ⟶ M.space :=
    { app := fun d => u.lift (w.leg.app d.src) ((Y.base ≫ e).app d.src) d.actor (w.tag h _ ▸ d.fits)
      naturality := by
        intro _ _ i d
        rw [u.natural]
        congr 1
        · exact w.leg.naturality ..
        · exact (Y.base ≫ e).naturality .. }
  suffices Y.gd.tgt ≫ w.leg = f from congrArg (·.app ⟨y,a,ha⟩) this
  refine g.unique s ?_ rfl ?_
  · apply Job.away_of_t
    apply hom_ext
    intro _ d
    exact (w.t _).trans (congrArg b.backdrop.param.app (Y.fix_here ..))
  rw [Category.assoc]
  change _ = Y.gd.tgt ≫ w.leg ≫ M.map
  rw [w.pb.w]
  symm
  apply hom_ext
  intro _ d
  change (Y.map.app (Y.act.act _ _ _)).val.1 = M.map.app (u.lift _ _ _ _)
  rw [Y.equivariant.act,u.over]
  exact O.lift_congr ((Y.equivariant.inputs d.src).trans (w.tag h _))
    rfl (w.pb.w_app d.src).symm

variable (hb : b.Admissible)

lemma zero {A} (x : M.special.space A) :
    M.flexBase.app (M.spIncl.app x) = (0 : R.Coord A) :=
  (congrArg O.t.app x.property).trans x.val.2.property

include hb in
lemma ex {A} (x : M.special.space A) : ∃! y, w.leg.app y = M.spIncl.app x :=
  w.landing.special_lift hb _ (zero x)

def special : M.special.space ⟶ Y.space where
  app x := (w.ex hb x).exists.choose
  naturality i x := by
    refine (w.ex hb _).unique (w.ex hb _).exists.choose_spec ?_
    rw [w.leg.naturality,(w.ex hb x).exists.choose_spec,M.spIncl.naturality]

lemma incl {A} (x : M.special.space A) :
    w.leg.app ((w.special hb).app x) = M.spIncl.app x :=
  (w.ex hb x).exists.choose_spec

lemma fiber : IsPullback (w.special hb) M.special.map Y.over O.spIncl := by
  have e : IsPullback (w.special hb) (𝟙 _) w.leg M.spIncl :=
    isPullback_of_app (hom_ext fun _ => w.incl hb)
      (fun _ _ _ _ e => e) (fun _ _ x h => ⟨x,(w.ex hb x).unique (w.incl hb _) h,rfl⟩)
  rw [Relative.over,← w.pb.w]
  exact e.paste_vert M.sp_cart

include h in
lemma inputs {A} (x : M.special.space A) :
    Y.input.app ((w.special hb).app x) = M.special.input.app x := by
  rw [w.tag h,w.incl,zero,T.adjust_at_zero]
  rfl

include h in
lemma action (g : M.jobLift.Grip) (s : (arrJob Y).Thin) (flex : M.Flex N) :
    M.special.act.Equivariant Y.act (w.special hb) := by
  apply Reframe.equivariant_mk (w.inputs h hb)
  intro A a x ha
  refine (w.ex hb _).unique (w.incl hb _) ?_
  obtain ⟨u⟩ := flex
  rw [w.motion h g s u,u.special _ _ _ _ (by rw [w.incl,zero]),M.equivariant_spIncl.act]
  exact M.act.act_congr rfl (w.incl hb x)

def comparison (h : Matches b.backdrop T N e)
    (g : M.jobLift.Grip) (s : (arrJob Y).Thin) (flex : M.Flex N) :
    Comparison Y M :=
  ⟨_,w.pb,_,hom_ext (fun _ => w.incl hb), w.fiber hb, w.action h hb g s flex⟩

end Wharf
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
