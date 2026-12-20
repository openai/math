module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.Presentation
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.MotionSeed

/-!
# Motion on the new stage

Semilinear maps in the input induce semilinear maps on points.
These are the seeds for motion.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

variable (F : Forest s C)
variable {X Y Z : ObFam C}

def source (x : F.D.Obj) : ObFam C := (F.present.tag x).index.val
theorem fits_source (x : F.D.Obj) : s.Fits (F.source x) := (F.present.tag x).index.property
def chart (x : F.D.Obj) : F.Point (F.source x) ≃+ x := (F.present.tag x).e

def Seed (t : ℝ) (x y : F.D.Obj) (m : x → y) : Prop :=
  ∃ (f : Maps (F.source x) (F.source y)) (hf : F.Semi t f),
    ∀ a, m (F.chart x a) = F.chart y (F.act t f hf a)

theorem seed_zero {x y} {m} (h : F.Seed 0 x y m) : IsHom x y m := by
  obtain ⟨f,hf,h⟩ := h
  let g : (F.source x).Arrow (F.source y) :=
    fun i => ⟨_, (F.M i).zero.mp (hf i)⟩
  let ix : F.obj (F.fits_source x) ≅ₒ x := F.present.iso x
  let iy : F.obj (F.fits_source y) ≅ₒ y := F.present.iso y
  let j := iy.hom.comp (F.transMap (F.fits_source x) (F.fits_source y) g)
  have e : (fun a => m (ix.hom a)) = j := funext h
  exact IsHom.of_comp_surjective ix.hom ix.surjective (e.symm ▸ j.isHom)

theorem seed_wire {x y : F.D.Obj} {m} (h : m ∈ F.D.wire x.mark y.mark) :
    F.Seed 0 x y m := by
  change ∃ f : (F.source x).Arrow (F.source y),
    F.map f = (F.present.tag x).unwrap (F.present.tag y) m at h
  obtain ⟨f,h⟩ := h
  refine ⟨_, F.semi_arrow f, fun a => ?_⟩
  have e : F.map f a = (F.chart y).symm (m (F.chart x a)) :=
    DFunLike.congr_fun h a
  exact ((F.chart y).eq_symm_apply.mp e).symm

theorem seed_comp {x y z : F.D.Obj} {t u m n}
    (h : F.Seed t x y m) (k : F.Seed u y z n) :
    F.Seed (t+u) x z (fun a => n (m a)) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  refine ⟨fun i a => g i (f i a), fun i => (F.M i).comp (hf i) (hg i), fun a => ?_⟩
  dsimp only
  rw [h, k, ← F.act_comp t u f hf g hg]
  rfl

def moved (t : ℝ) (X : ObFam C) : ObFam C :=
  fun i => (F.M i).twist t (X i)

theorem fits_moved (t) (h : s.Fits X) : s.Fits (F.moved t X) :=
  h.congr fun i => ((F.M i).tw_wt t (X i)).symm

def up (t) (X : ObFam C) : F.Point X →+ F.Point (F.moved t X) :=
  F.act t (fun _ a => a) (fun i => (F.M i).push t (X i))

def down (t) (X : ObFam C) : F.Point (F.moved t X) →+ F.Point X :=
  F.act (-t) (fun _ a => a) (fun i => (F.M i).pull t (X i))

theorem down_up (t) (a : F.Point X) : F.down t X (F.up t X a) = a := by
  have e : (F.down t X).comp (F.up t X) = AddMonoidHom.id _ := by
    erw [down, up, act_comp, ← F.map_id X, map]
    exact F.act_congr (add_neg_cancel _) rfl
  exact DFunLike.congr_fun e a

theorem up_down (t) (a : F.Point (F.moved t X)) : F.up t X (F.down t X a) = a := by
  have e : (F.up t X).comp (F.down t X) = AddMonoidHom.id _ := by
    erw [down, up, act_comp, ← F.map_id (F.moved t X), map]
    exact F.act_congr (neg_add_cancel _) rfl
  exact DFunLike.congr_fun e a

def descend (t) (X : ObFam C) : F.Point (F.moved t X) ≃+ F.Point X where
  __ := F.down t X
  invFun := F.up t X
  left_inv := F.up_down t
  right_inv := F.down_up t

def twistMark (t : ℝ) (x : F.D.Obj) : F.D.Mark x :=
  ⟨⟨_, F.fits_moved t (F.fits_source x)⟩, (F.descend t (F.source x)).trans (F.chart x)⟩

theorem adm_twistMark (t : ℝ) (x : F.D.Obj) (U) :
    F.D.adm (F.twistMark t x) U ↔ F.D.adm x.mark U := by
  let A := F.source x
  let B := F.moved t A
  let c := F.chart x
  let d := (F.descend t A).trans c
  change (∃ V : B.Cuts, F.cut V = U.comap d) ↔ ∃ V : A.Cuts, F.cut V = U.comap c
  constructor
  · rintro ⟨V,hV⟩
    let W : A.Cuts := fun i => ⟨(V i).sg, ((F.M i).tw_adm t (A i) _).mp (V i).adm⟩
    refine ⟨W, ?_⟩
    ext a
    have e : F.up t A a ∈ F.cut V ↔ a ∈ F.cut W :=
      F.mem_cut_act (X := A) (Y := B) (U := W) (V := V) t (fun _ a => a)
        (fun i => (F.M i).push t (A i)) (fun _ _ => Iff.rfl) a
    rw [← e, hV]
    change c (F.down t A (F.up t A a)) ∈ U ↔ c a ∈ U
    rw [down_up]
  · rintro ⟨V,hV⟩
    let W : B.Cuts := fun i => twistCut (F.M i) t (V i)
    refine ⟨W, ?_⟩
    ext a
    have e : F.down t A a ∈ F.cut V ↔ a ∈ F.cut W :=
      F.mem_cut_act (X := B) (Y := A) (U := W) (V := V) (-t) (fun _ a => a)
        (fun i => (F.M i).pull t (A i)) (fun _ _ => Iff.rfl) a
    rw [← e, hV]; rfl

theorem vol_twistMark (t : ℝ) (x : F.D.Obj) :
    F.D.wt (F.twistMark t x) ⊤ = x.vol := by
  let A := F.source x
  let B := F.moved t A
  have h : s.Fits A := F.fits_source x
  have k : s.Fits B := F.fits_moved t h
  change F.wt (X := B) ⊤ = F.wt (X := A) ⊤
  rw [← F.cut_top A, ← F.cut_top B, F.wt_cut h, F.wt_cut k]
  exact congrArg s.score (funext fun i => (F.M i).tw_wt t (A i))

def seed : F.D.MotionSeed where
  Seed := F.Seed
  zero := F.seed_zero
  wire := F.seed_wire
  comp := F.seed_comp
  tw := F.twistMark
  push t x := ⟨fun _ a => a, fun i => (F.M i).push t (F.source x i),
    fun a => congrArg (F.chart x) (F.down_up t a).symm⟩
  pull t x := ⟨fun _ a => a, fun i => (F.M i).pull t (F.source x i), fun _ => rfl⟩
  adm := F.adm_twistMark
  vol := F.vol_twistMark

abbrev motion (u : ℝ) (hu : 0 < u) := F.seed.motion u hu

variable {x y z : F.D.Obj}

theorem act_semi (u hu) (h : s.Fits X) (k : s.Fits Y) (t) (f : Maps X Y) (hf : F.Semi t f) :
    (F.motion u hu).Semi t (F.obj h) (F.obj k) (F.act t f hf) :=
  F.seed.semi u hu ⟨f, hf, fun _ => rfl⟩

def pre (l : F.portal.Link X x) : x →+ F.Point X := l.iso.symm.hom.toAdd
def post (l : F.portal.Link X x) : F.Point X →+ x := l.iso.hom.toAdd

theorem pre_post (l : F.portal.Link X x) (a) : F.pre l (F.post l a) = a :=
  l.iso.symm_apply_apply a

def mapSemi (l : F.portal.Link X x) (m : F.portal.Link Y y) (t)
    (f : Maps X Y) (hf : F.Semi t f) : x →+ y :=
  (F.post m).comp ((F.act t f hf).comp (F.pre l))

def swing (u hu) : F.portal.Swing F.M (F.motion u hu) where
  mapSemi := F.mapSemi
  semi l m t f hf := by
    have h := F.act_semi u hu l.bound m.bound t f hf
    exact without_expected_type (h.pre l.iso.symm.hom.isHom).post m.iso.hom.isHom
  mapSemi_zero _ _ _ := rfl
  mapSemi_comp l m n t t' f hf g hg := by
    ext a
    simp only [mapSemi, AddMonoidHom.comp_apply, pre_post]
    rw [← F.act_comp t t' f hf g hg]
    rfl

end Forest
end OAI.NumberTheory.ShaFiniteness.StagePortal
