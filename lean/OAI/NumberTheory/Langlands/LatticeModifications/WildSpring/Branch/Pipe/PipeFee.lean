module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.VDivNear

/-!
# Pulling a fee along a pipe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Pipe

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

open Crewed

variable {T : Trait S} {d : Trickle b O} {h : VHeight (O.param T)}
  {X : Model O T} {Y : Model O (b.trait T)}

def dock (Y : Model O (b.trait T)) : Y.special.space ⟶ Window Y where
  app y := ⟨Y.spIncl.app y,
    show b.Clear (Y.farm.t.app (Y.farm.spIncl.app y)) by
      erw [Y.farm.t_spIncl]; exact b.clear_zero⟩
  naturality φ y := Subtype.ext (Y.spIncl.naturality φ y)

variable (P : Pipe d X Y)

def sp : Y.special.space ⟶ X.special.space where
  app y :=
    ⟨(P.go.app ((dock Y).app y),y.val.2),
     (P.square _).trans ((d.sp_tip _ _ (Y.farm.t_spIncl y)).trans y.2)⟩
  naturality φ y := Subtype.ext (Prod.ext (((dock Y) ≫ P.go).naturality φ y) rfl)

namespace Acts

variable {P : Pipe d X Y}

def special (a : P.Acts) : Special.Map (.refl O) Y.special X.special where
  map := P.sp
  over := rfl
  equivariant := by
    refine Reframe.equivariant_mk (fun _ => rfl) ?_
    intro B x y hx
    refine Subtype.ext (Prod.ext ?_ rfl)
    change P.go.app ((dock Y).app (Y.special.act.act x y hx)) =
      X.act.act (Shape.Actor.lower _ x) (P.go.app ((dock Y).app y)) _
    symm
    exact a _ _ _ _ rfl

abbrev liftGD (Y : Model O (b.trait T)) := Y.gd.restrict (b.enter Y.flexBase)

lemma fits_arrow (r : (liftGD Y).arr A) :
    r.val.actor.Fits (Y.input.app r.left.val) := by
  show r.val.actor.Fits (Y.input.app ((b.enter Y.flexBase).app r.left))
  rw [← r.edge.src]
  exact r.val.fits

def flow (a : P.Acts) : GD.Map (liftGD Y) X.gd P.go where
  arr := {
    app r := ⟨P.go.app r.left, r.val.actor, by rw [P.inputs]; exact fits_arrow _⟩
    naturality φ r := Reframe.Arrow.ext (P.go.naturality φ r.left) rfl
  }
  src _ := rfl
  tgt r := a r.left r.right r.val.actor (fits_arrow _)
    ((Y.act.act_congr rfl r.edge.src.symm).trans r.edge.tgt)
  comp _ _ _ := Reframe.Arrow.ext rfl rfl

def fromSp (Y : Model O (b.trait T)) : GD.Map Y.special.gd (liftGD Y) (dock Y) :=
  Y.gdSp.lift _ rfl

lemma flow_sp (a : P.Acts) :
    (fromSp Y).trans a.flow = a.special.gdMap.trans X.gdSp := by
  -- left actor lowered once, right twice
  have ext {i j : GD.Map Y.special.gd X.gd (dock Y ≫ P.go)} (h : i.arr = j.arr) :
      i = j := by cases i; cases j; cases h; rfl
  apply ext
  ext B r
  exact Reframe.Arrow.ext rfl (Shape.Actor.lower_lower r.actor le_rfl le_rfl).symm

end Acts

lemma zarNear (Y : Model O (b.trait T)) :
    Y.param.ZarNear (b.enter Y.flexBase) := by
  intro A y p hp
  refine ⟨_, b.u_not_mem hp, ?_⟩
  intro B φ hu
  refine ⟨⟨_,?_⟩,rfl⟩
  change b.Clear (Y.flexBase.app (Y.space.map φ y))
  rw [Y.flexBase.naturality, Clear, drop_map, Polynomial.aeval_algHom_apply]
  exact hu

abbrev above (Y : Model O (b.trait T)) := Y.param.onChoices (b.enter Y.flexBase)

lemma away : (above Y).Away X.param P.go := by
  intro A y h
  change IsUnit (drop (X.flexBase.app (P.go.app y)))
  rw [P.t]
  exact (b.clear _ y).away h

abbrev res (Y : Model O (b.trait T)) : VDivR Y.param →ₗ[ℝ] VDivR (above Y) :=
  VDivR.pull (Y.gd.restrictMap _) (Y.param.choicesAway _)

lemma res_surjective [VNearAPI R.k] (Y : Model O (b.trait T)) :
    Function.Surjective (res Y) := by
  intro δ
  change δ ∈ LinearMap.range (res Y)
  induction δ using RealCoeff.inductionOn with
  | of' d =>
    obtain ⟨d,rfl⟩ := (VNearAPI.bijective (zarNear Y)).2 d
    exact ⟨RealCoeff.of d, VDivR.pull_of ..⟩
  | add _ _ h g => exact add_mem h g
  | smul _ _ h => exact Submodule.smul_mem _ _ h

namespace Acts
variable {P}

def Streams (a : P.Acts) (D : VDivR X.param) (E : VDivR Y.param) : Prop :=
  res Y E = VDivR.pull a.flow P.away D

lemma streams [VNearAPI R.k] (a : P.Acts) (D : VDivR X.param) :
    ∃ E, a.Streams D E := res_surjective Y _

namespace Streams

variable {a : P.Acts} {D : VDivR X.param} {E : VDivR Y.param}

lemma eval (g : a.Streams D E) (C : ValEnv R.k) (y : Window Y C.R) (hy hx) :
    VDivR.eval C y.val hy E = VDivR.eval C (P.go.app y) hx D := by
  have hu : (above Y).val y ≠ 0 := hy
  exact (VDivR.eval_pull C hu (Y.gd.restrictMap _) (Y.param.choicesAway _) E).symm.trans
    ((congrArg _ g).trans (VDivR.eval_pull C hu a.flow P.away D))

lemma cl (g : a.Streams D E) :
    EPicR.pull a.special.gdMap (X.cl D) = Y.cl E := by
  have eq : EPicR.pull a.flow (VDivR.cls D) =
      EPicR.pull (Y.gd.restrictMap (b.enter Y.flexBase)) (VDivR.cls E) :=
    (VDivR.cls_pull a.flow P.away D).symm.trans ((congrArg VDivR.cls g.symm).trans
      (VDivR.cls_pull _ (Y.param.choicesAway _) E))
  change EPicR.pull _ (EPicR.pull X.gdSp _) = _
  rw [← EPicR.pull_comp, ← a.flow_sp]
  change EPicR.pull ((fromSp Y).trans a.flow) _ = _
  rw [EPicR.pull_comp, eq, ← EPicR.pull_comp]
  rfl

end Streams
end Acts
end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Pipe
