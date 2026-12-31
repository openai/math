module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Lifting the reparameterization between models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

open Crewed

variable {T : Trait S} {d : Trickle b O} {h : VHeight (O.param T)}
  {X : Model O T} {Y : Model O (b.trait T)}

class CutNormal (k : Type) [Field k] : Prop where
  cut {X Y : Space k} {f : X ⟶ Y} : Charted Y → NormalP Y → OpenImm f → NormalP X

abbrev tunnel (b : Branch R.toGround) (W : Job R.toGround) : W.Lift :=
  ⟨_, b.enter W.t⟩

lemma tunnel_clean [ChartedAPI R.k] [CutNormal R.k] (b : Branch R.toGround)
    {W : Job R.toGround} (hw : W.Clean) : (b.tunnel W).job.Clean := by
  have op := b.open_enter W.t
  exact ⟨hw.charted.openImm op, CutNormal.cut hw.charted hw.normal op,
    (b.tunnel W).nz.symm ▸ hw.dense.preimage op.isOpenMap⟩

abbrev Window (Y : Model O (b.trait T)) := b.Reach Y.flexBase

def baseGo (d : Trickle b O) (Y : Model O (b.trait T)) :
    Window Y ⟶ O.space where
  app y := d.tip (Y.map.app y.val) y.2
  naturality _ _ := (d.tip_congr (Y.map.naturality _ _)).trans (d.map_tip ..).symm

structure Pairing (d : Trickle b O) (h : VHeight (O.param T))
    (X : Model O T) (Y : Model O (b.trait T)) : Prop where
  valid : O.Valid
  old : h.IsModel X.map
  new : ((d.steam h).over Y.map).Represented

lemma Pairing.lift [HeightModelAPI R.k] (p : Pairing d h X Y)
    {W : Job R.toGround} (hw : W.Clean) (f : W.space ⟶ Window Y)
    (aw : W.param.Away Y.param (f ≫ b.enter _)) :
    ∃! i, i ≫ X.map = f ≫ baseGo d Y := by
  have a : W.param.Away (O.param T) (f ≫ baseGo d Y) :=
    fun _ x hu => d.away T ⟨_,(f.app x).2⟩ (aw x hu)
  refine p.old.lift p.valid.charted hw.charted hw.normal hw.dense a ?_
  have aw' : W.param.Away ((Trickle.now b O T).over Y.map) (f ≫ b.enter _) := aw
  have eq : VHeight.pull aw' ((d.steam h).over Y.map) = VHeight.pull a h := by
    funext C x
    exact d.steam_clear h C (Y.map.app (f.app x.val).val)
      (aw.ne C x.2) (f.app x.val).2
  exact eq ▸ p.new.pull aw'

structure Pipe (d : Trickle b O) (X : Model O T) (Y : Model O (b.trait T)) where
  go : Window Y ⟶ X.space
  sq : go ≫ X.map = baseGo d Y

namespace Pipe
variable (P : Pipe d X Y)

lemma square (y : Window Y A) :
    X.map.app (P.go.app y) = d.tip (Y.map.app y.val) y.2 :=
  congrArg (fun f => f.app y) P.sq

lemma t (y : Window Y A) :
    X.flexBase.app (P.go.app y) = b.run.app (Y.flexBase.app y.val) :=
  (congrArg O.t.app (P.square y)).trans (d.t_tip ..)

lemma scalar (y : Window Y A) :
    X.param.val (P.go.app y) = Polynomial.aeval (Y.param.val y.val) b.f :=
  (congrArg drop (P.t y)).trans (b.drop_run _)

lemma inputs (y : Window Y A) :
    X.input.app (P.go.app y) = Y.input.app y.val := by
  rw [X.input_eq, P.t, Y.input_eq]
  exact (b.eval_trait (C:=R.Coord A) _ T).symm

/-- Compatible with re-framing actors. -/
def Acts : Prop :=
  ∀ {A} (y z : Window Y A) a ha, Y.act.act a y.val ha = z.val →
    X.act.act a (P.go.app y) (by rwa [P.inputs]) = P.go.app z

abbrev W (Y : Model O (b.trait T)) := (b.tunnel Y.farm.arrow.job).job

def starts : (W Y).space ⟶ Window Y where
  app r := ⟨r.val.src,r.2⟩
  naturality _ _ := rfl

lemma t_ends (r : (W Y).space A) :
    Y.flexBase.app (Y.gd.tgt.app r.val) = Y.flexBase.app r.val.src :=
  (congrArg O.t.app (Y.equivariant.act ..)).trans (O.t_lift ..)

def ends : (W Y).space ⟶ Window Y where
  app r := ⟨Y.gd.tgt.app r.val,show b.Clear _ from (t_ends r).symm ▸ r.2⟩
  naturality φ r := Subtype.ext (Y.gd.tgt.naturality φ r.val)

def via : (W Y).space ⟶ X.space where
  app r := X.act.act r.val.actor (P.go.app (starts.app r)) (by rw [P.inputs]; exact r.val.fits)
  naturality _ _ := by
    rw [X.act.map_act]
    exact X.act.act_congr rfl ((starts ≫ P.go).naturality ..)

lemma via_square [LiningAPI R] (v : O.Valid) :
    P.via ≫ X.map = ends ≫ baseGo d Y := by
  ext A r
  let y := starts.app r
  let z := ends.app r
  let a := r.val.actor
  have ha : a.Fits (Y.input.app y.val) := r.val.fits
  change X.map.app (X.act.act a (P.go.app y) _) = d.tip (Y.map.app z.val) _
  rw [X.equivariant.act]
  have hb : a.Fits ((b.trait T).input.app (O.t.app (Y.map.app y.val))) := by
    rw [Y.input_eq] at ha
    exact ha
  refine Eq.trans ?_ ((d.lift_tip v _ y.2 _ _ hb ((b.trait T).allowed _)).trans ?_)
  · refine O.lift_congr ?_ rfl (P.square y)
    erw [P.square, d.input_tip]
  · exact d.tip_congr (Y.equivariant.act a y.val ha).symm

lemma acts_of_clean [HeightModelAPI R.k] [LiningAPI R] (p : Pairing d h X Y)
    (hw : (W Y).Clean) : P.Acts := by
  have eq : P.via = ends ≫ P.go := by
    refine (p.lift hw ends ?_).unique (P.via_square p.valid) ?_
    · intro A r hu
      change IsUnit (drop (Y.flexBase.app (Y.gd.tgt.app r.val)))
      rw [t_ends]
      exact hu
    · exact (Category.assoc ..).trans (by rw [P.sq])
  intro A y z a ha hz
  let r : (W Y).space A := ⟨⟨y.val,a,ha⟩,y.2⟩
  exact (congrArg (fun f => f.app r) eq).trans
    (congrArg P.go.app (show ends.app r = z from Subtype.ext hz))

end Pipe

lemma Pairing.exists_pipe [HeightModelAPI R.k] [ChartedAPI R.k] [CutNormal R.k]
    [LiningAPI R] [Crewed.AirAPI S] [Crewed.ClimateAPI S]
    (p : Pairing d h X Y) (hy : Y.Nice) :
    ∃ P : Pipe d X Y, P.Acts := by
  have cl := hy.climate
  obtain ⟨i,hi,-⟩ := p.lift (b.tunnel_clean cl.toClean) (𝟙 _) (fun _ _ => id)
  let P : Pipe d X Y := ⟨i,hi⟩
  exact ⟨P,P.acts_of_clean p (b.tunnel_clean cl.arrow.toClean)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
