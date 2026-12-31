module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Core
public import OAI.NumberTheory.Langlands.AG.VDivBare
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.IsoAbove

/-!
# Vertical modifications with parameter line
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG

variable {G : Ground}

structure Job (G : Ground) where
  space : Space G.k
  t : space ⟶ G.line

namespace Job

variable (X : Job G)

/-- The parameter function, without equivariance. -/
def param : Parameter (GD.discrete X.space) where
  val x := core.proj G.p _ (X.t.app x)
  map φ x := by
    rw [X.t.naturality]
    exact congrArg (fun h ↦ h.hom (X.t.app x)) (core.map_proj G.p φ).symm
  inv h := congrArg _ (congrArg _ (h.src.symm.trans h.tgt))

def nz : Set X.space.Pt := X.param.sec.zeroSetᶜ

structure Clean : Prop where
  charted : Charted X.space
  normal : NormalP X.space
  dense : Dense X.nz

/-- Raw lift, e.g. a modification. -/
structure Lift where
  space : Space G.k
  map : space ⟶ X.space

abbrev root : X.Lift := ⟨_, 𝟙 _⟩

namespace Lift
variable {X} (Y : X.Lift)

abbrev job : Job G := ⟨Y.space, Y.map ≫ X.t⟩

abbrev trans (Z : Y.job.Lift) : X.Lift := ⟨Z.space, Z.map ≫ Y.map⟩

lemma root_job : X.root.job = X := rfl

lemma trans_job (Z : Y.job.Lift) : (Y.trans Z).job = Z.job := rfl

/-- Vertical modification with relative ampleness. -/
structure Noble : Prop extends Y.job.Clean where
  proper : PQPProper Y.map
  iso : IsoAbove Y.map X.nz
  ample : ∃ L : VLine Y.job.param, RelAmple Y.map L.line.val

lemma nz : Y.job.nz = Space.ptMap Y.map ⁻¹' X.nz :=
  congrArg (·ᶜ) (QC.Sec.zeroSet_pull X.param.sec Y.map)

lemma away : Y.job.param.Away X.param Y.map := fun _ _ => id

end Lift

variable (X' : Job G)

lemma away_of_t (f : X.space ⟶ X'.space) (e : f ≫ X'.t = X.t) :
    X.param.Away X'.param f := by
  intro A x h
  change IsUnit (core.proj G.p _ ((f ≫ X'.t).app x))
  rw [e]
  exact h

lemma away_of_square {X X' : Job G} {Y : X.Lift} {Y' : X'.Lift}
    {f} (a : X.param.Away X'.param f) {g : Y.space ⟶ Y'.space}
    (s : g ≫ Y'.map = Y.map ≫ f) :
    Y.job.param.Away Y'.job.param g := by
  intro A y h
  change IsUnit (X'.param.val ((g ≫ Y'.map).app y))
  rw [s]
  exact a _ h

end Job

open Job

/-- Relative pullback in normal models. -/
structure Pulled {X X' : Job G} (f : X.space ⟶ X'.space)
    (Y : X.Lift) (Y' : X'.Lift) (g : Y.space ⟶ Y'.space) : Prop where
  over : g ≫ Y'.map = Y.map ≫ f
  lift {W : Job G} (hw : W.Clean)
    (a : W.space ⟶ X.space) (b : W.space ⟶ Y'.space)
    (ha : W.param.Away X.param a) (s : b ≫ Y'.map = a ≫ f) :
    ∃ c, c ≫ Y.map = a

class LiftAPI (G : Ground) : Prop where
  root {X : Job G} : X.Clean → X.root.Noble
  trans {X : Job G} {Y : X.Lift} {Z : Y.job.Lift} :
    Y.Noble → X.Clean → Z.Noble → (Y.trans Z).Noble
  pull {X X' : Job G} {Y' : X'.Lift} :
    Y'.Noble → X.Clean → X'.Clean →
      ∀ ⦃f⦄, X.param.Away X'.param f →
        ∃ Y g, Lift.Noble Y ∧ Pulled f Y Y' g
  unique {X W : Job G} {Y : X.Lift} :
    Y.Noble → X.Clean → W.Clean →
      ∀ ⦃f⦄, W.param.Away X.param f →
        ∀ ⦃a b⦄, a ≫ Y.map = f → b ≫ Y.map = f → a = b

alias Job.Clean.root := LiftAPI.root
alias Job.Lift.Noble.trans := LiftAPI.trans
alias Job.Lift.Noble.pull := LiftAPI.pull
alias Job.Lift.Noble.unique := LiftAPI.unique

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
