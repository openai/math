module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Delta
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.AG.GD.Fresh

/-!
# Climate for models and their arrows
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Farm

variable (M : Farm O)

abbrev job : Job R.toGround := ⟨M.space, M.t⟩

abbrev arrow : Link M.job := ⟨M.gd.arr, M.gd.src, M.gd.tgt⟩

lemma job_param : M.job.param = M.param.bare := rfl

/-- Correspondences used as test links induce special arrows on
their reduced special fibre. Here this is stated for any charted
base on which the source is special. -/
structure Test (L : Link M.job) : Prop extends L.Fine where
  tended : L.Tended
  projects {W : Space R.k} (hw : Charted W)
    (u : W ⟶ L.space) (x : W ⟶ M.special.space)
    (h : x ≫ M.spIncl = u ≫ L.src) :
    ∃ a, a ≫ M.special.gd.src = x ∧ a ≫ M.special.gd.tgt ≫ M.spIncl = u ≫ L.dst

/-- Retraction from total arrows over the special fibre back
to special arrows. We ask for it in families, with the retraction
identity after any further pullback. No group law is needed. -/
def Mirrors : Prop :=
  ∀ ⦃W : Space R.k⦄, Charted W →
    ∀ (u : W ⟶ M.gd.arr) (x : W ⟶ M.special.space),
      x ≫ M.spIncl = u ≫ M.gd.src →
    ∃ a, a ≫ M.special.gd.src = x ∧ a ≫ M.special.gd.tgt ≫ M.spIncl = u ≫ M.gd.tgt ∧
      ∀ ⦃Z : Space R.k⦄ (v : Z ⟶ W) (b), b ≫ M.gdSp.arr = v ≫ u → v ≫ a = b

structure Climate : Prop extends M.job.Clean where
  fresh : M.gd.Fresh
  normal_arr : NormalP M.gd.arr
  sp : Charted M.special.space
  closed : ClosedImm M.spIncl
  range : Set.range (ptMap M.spIncl) = M.param.sec.zeroSet
  mirrors : M.Mirrors

end Farm

namespace Crewed

class ClimateAPI (S : Shape R) : Prop where
  joint {O : Layer S} {M : Farm O} : M.Climate → ∀ ⦃L⦄, M.Test L → L.Joint
  arrow {O : Layer S} {M : Farm O} : M.Climate → M.Test M.arrow
  good {O : Layer S} {M : Farm O} : M.Climate → M.param.Good
  sees {O : Layer S} {M : Farm O} : M.Climate → M.Sees
  center {O : Layer S} {M : Farm O} : M.Climate →
    ∀ x, ∃ t : M.param.Touch, t.center = ptMap M.spIncl x
  rows {O : Layer S} {M : Farm O} : M.Climate → Nonempty M.param.Rows
  vertical {O : Layer S} {M : Farm O} : M.Climate → ∀ L : VLine M.job.param,
    ∃ V : VLine M.param, V.line.val = L.line.val ∧ VDiv.bare V.div = L.div
  bare {O : Layer S} {M : Farm O} : M.Climate →
    Function.Bijective (VDiv.bare (t := M.param))
  bareR {O : Layer S} {M : Farm O} : M.Climate →
    Function.Bijective (VDivR.bare (t := M.param))
  pure_sp {O : Layer S} {M : Farm O} : M.Climate → ∀ ⦃n⦄, PureDim M.space (n+1) →
    PureDim M.special.space n
  dim_sp {O : Layer S} {M : Farm O} : M.Climate → ∀ ⦃n⦄, PureDim M.space (n+1) →
    DimLE M.special.space n
  transplant {O P : Layer S} {M : Farm O} {N : Farm P} :
    M.Climate → N.Climate →
    ∀ ⦃f g : M.Map N⦄, f.map = g.map → f.transplant = g.transplant

end Crewed

namespace Farm.Climate

alias joint := ClimateAPI.joint
alias arrow := ClimateAPI.arrow
alias good := ClimateAPI.good
alias sees := ClimateAPI.sees
alias center := ClimateAPI.center
alias rows := ClimateAPI.rows
alias vertical := ClimateAPI.vertical
alias bare := ClimateAPI.bare
alias bareR := ClimateAPI.bareR
alias pure_sp := ClimateAPI.pure_sp
alias dim_sp := ClimateAPI.dim_sp
alias transplant := ClimateAPI.transplant

lemma agree [ClimateAPI S] [LinkAPI R.toGround] {M : Farm O} (m : M.Climate)
    {L} (h : M.Test L) (d : VDivR M.param) :
    VDivR.barePull (u := M.param) L.away d =
      VDivR.barePull (u := M.param) h.toFine.away d := by
  erw [← VDivR.barePull_bare, ← VDivR.barePull_bare (u := M.param) h.toFine.away d]
  exact (m.joint h).agreeR m.toClean _

end Farm.Climate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
