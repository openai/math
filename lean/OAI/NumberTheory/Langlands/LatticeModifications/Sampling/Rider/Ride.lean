module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ArcTests
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayRun
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fount.FlatStitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WingDry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb

/-! # Flat arc transport for a rider -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}


/-- Reading over a site with selected center and face lift. -/
@[ext] structure Rider (W : World C σ X) (ct : Y.Activation r C)
    (ℓ : D.Stone) (p : Face H) where
  site : X
  frame : C.Framed
  vec : F.Vec σ
  has : W.has frame vec site
  sel : point (ct.root ℓ frame vec).pt ⊥ ∈ s.set
  lift : p.A ⟶ F.ring
  eq : p.point lift = ct.pt ℓ frame vec

namespace Rider
variable {p : Face H}

def root (x : Rider W ct ℓ p) := ct.root ℓ x.frame x.vec

structure Ride (x : Rider W ct ℓ p) (J : Fount F) where
  seat : J.Spot → Rider W ct ℓ p
  arc : C.FlatArc J.A
  vec : F.FlatVec σ J.A
  sees (z) : arc.eval z = (seat z).frame ∧ vec.atPt z = (seat z).vec
  test : W.Test ct s ℓ arc vec (fun z => (seat z).site)
  center : seat J.z = x
  root (z) : (seat z).root = x.root

variable [NeZero O.level]
open Shape
variable (x : Rider W ct ℓ p)

def Knits (y : Rider W ct ℓ p) : Prop :=
  y.frame.pilot.data = stitch (by exact_mod_cast NeZero.pos O.level) x.frame.pilot.data
    ((dataMap Y).app (p.point y.lift))

omit [NeZero O.level] in
lemma time : x.lift p.clock = ct.t := by
  rw [p.clock_eq]
  change Y.timeSec.eval (p.point _) = _
  rw [x.eq]
  exact ct.param ..

def ped (p : Face H) (i : σ) := core.proj R.p _ (Y.vec.app p.x i)

omit [NeZero O.level] in
lemma ped_map (f : p.A ⟶ F.ring) (i) :
    f (ped p i) = core.proj R.p _ (Y.vec.app (p.point f) i) := by
  change _ = core.proj _ _ (Y.vec.app (Y.space.map f p.x) i)
  rw [Y.vec.naturality]
  exact ConcreteCategory.congr_hom (core.map_proj R.p f).symm _

omit [NeZero O.level] in
lemma ped_eq (i) : x.lift (ped p i) = x.vec i := by
  rw [ped_map,x.eq]
  exact (ct.arrived ..).vec i

omit [NeZero O.level] in
lemma raw : (dataMap Y).app (p.point x.lift) = (S.forget le_top).app x.frame.pilot.data := by
  rw [x.eq]
  exact (ct.arrived ..).layer.data

omit [NeZero O.level] in
lemma track (f : p.A ⟶ F.ring) (t : f p.clock = ct.t)
    (res : f ≫ F.red = x.lift ≫ F.red)
    (a : C.Framed) (v : F.Vec σ) (hv : ∀ i, f (ped p i) = v i)
    (y : (dataMap Y).app (p.point f) = (S.forget le_top).app a.pilot.data)
    (badge : a.pilot.badge = x.frame.pilot.badge) :
    p.point f = ct.pt ℓ a v ∧ ct.root ℓ a v = x.root := by
  have r : Y.space.map F.red (p.point f) =
      Y.space.map F.red (ct.pt ℓ x.frame x.vec) := by
    rw [←x.eq]
    change Y.space.map F.red (Y.space.map f _) = _
    rw [←Y.space.map_comp,res,Y.space.map_comp]
    rfl
  have e : p.point f = ct.pt ℓ a v := by
    refine (ct.unique ..).unique ⟨⟨?_,y,?_⟩,fun i => (ped_map f i).symm.trans (hv i)⟩
      (ct.arrived ..)
    · exact (p.clock_eq f).symm.trans t
    · rw [badge,←Y.map.naturality,r,Y.map.naturality]
      exact (ct.arrived ..).layer.pick
  refine ⟨e,RootPt.ext badge (Y.spIncl_injective ?_)⟩
  rw [root,←ct.red,←ct.red,←e,r]

lemma follow [MulAction R.JAll X] (hw : W.Valid) (J : Fount F) (y : p.A ⟶ J.cup)
    (center : y ≫ J.taste J.z = x.lift)
    (t : y p.clock = J.pour ct.t)
    (near : ∀ b, J.flavor (y b - J.pour (x.lift b)) < 1) :
    ∃ r : x.Ride J, ∀ z, (r.seat z).lift = y ≫ J.taste z ∧ x.Knits (r.seat z) := by
  let u := (dataMap Y).app p.x
  have e : (S.forget le_top).app x.frame.pilot.data = (S.atlas _).map x.lift u :=
    x.raw.symm.trans ((dataMap Y).naturality ..)
  obtain ⟨a,az,ay⟩ := J.stitch_arc (show 0 < (O.level : ℕ∞) by exact_mod_cast NeZero.pos O.level)
    x.frame ((S.atlas _).map y u) (by rw [←(S.atlas _).map_comp,center,e])
    (fun i => by rw [e,pixel_map,pixel_map]; exact near _)
  let v : F.FlatVec σ J.A := fun i => y (ped p i)
  have vh : v.Still := fun i => ⟨(x.vec i).1,by
    have h := near (ped p i)
    rw [x.ped_eq] at h
    exact h⟩
  have vz : v.atPt J.z = x.vec :=
    funext fun i => (ConcreteCategory.congr_hom center _).trans (x.ped_eq i)
  obtain ⟨g,hg,gz,gh⟩ := hw.through (a := a) vh (z := J.z) (x := x.site)
    (by rw [az,vz]; exact x.has)
  let f z := y ≫ J.taste z
  have knit z : (a.eval z).pilot.data =
      stitch (show 0 < (O.level : ℕ∞) by exact_mod_cast NeZero.pos O.level)
      x.frame.pilot.data ((dataMap Y).app (p.point (f z))) := by
    rw [ay,← (S.atlas _).map_comp]
    exact congrArg _ ((dataMap Y).naturality ..).symm
  have h z := x.track (f z)
    (by change J.taste z (y _) = _; rw [t]; exact ConcreteCategory.congr_hom (J.sip z) _)
    (by
      ext b
      change F.red ((f z) b) = F.red (x.lift b)
      rw [← sub_eq_zero, ← map_sub]
      apply F.residue_eq_zero.mpr
      rw [← show J.taste z (J.pour (x.lift b)) = x.lift b from ConcreteCategory.congr_hom (J.sip z) _]
      change ‖J.taste z (y b) - J.taste z _‖ < 1
      rw [←map_sub]
      exact ((F.eval z).bound _).trans_lt (near b))
    (a.eval z) (v.atPt z) (fun _ => rfl) (by rw [knit,forget_stitch])
    (by rw [←az]; exact a.stable_badge ..)
  let seat z : Rider W ct ℓ p := ⟨g z,_,_,gh z,
    by rw [(h z).2]; exact x.sel, f z, (h z).1⟩
  exact ⟨⟨seat,a,v,fun _ => ⟨rfl,rfl⟩,⟨J.curve,vh,⟨x.root,x.sel,fun z => (h z).2⟩,hg,gh⟩,
    Rider.ext gz az vz center,fun z => (h z).2⟩,fun z => ⟨rfl,knit z⟩⟩

end Rider
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
