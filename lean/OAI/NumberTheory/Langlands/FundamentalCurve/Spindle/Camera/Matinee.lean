module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Screenings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Exhibit
import OAI.NumberTheory.Langlands.GradeBasic

/-!
# Field rank limit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory

namespace Camera
variable (a : Camera U Λ H)

abbrev venue (w : Tree) (c : Col) (i) := Sb (c.eval (w.eval (a.X i)))

variable {c : Col} {i : I}

def record (x : a.venue w c i) : a.fields w c i :=
  fun j => RankIcc.cut ((a.chain w c i).le j) x

abbrev gr (x : a.venue w c i) := (a.drum w c i).g.grSub x

abbrev showAt := (a.dial w c i).set

lemma at_record (x : a.venue w c i) (k) :
    ((a.drum w c i).atCut k (a.gr x)).val = ((a.drum w c i).g.cut k).push x :=
  (a.drum w c i).g.grSub_inf_block _ _

lemma record_eq (x : a.venue w c i) :
    a.record x = (a.dial w c i).read (a.gr x) := by
  funext j
  apply RankIcc.ext
  rw [Scroll.read, Scroll.stamp,a.at_record,RelA.pull_push,Scroll.hi,Scroll.lo]
  simp [record]

lemma show_record (x : a.venue w c i) : a.showAt (a.record x) = a.gr x := by
  rw [a.record_eq]
  exact (a.dial w c i).forth ((a.drum w c i).g.stable_grSub _)

lemma size_record (x : a.venue w c i) (j) :
    rk (a.record x j) = rk (((a.drum w c i).g.cut (a.idx w c i j)).push x) := by
  rw [a.record_eq,Scroll.read, Scroll.size, Belt.ranks, a.at_record]

abbrev array (x : a.scorecard w c) : a.cord w c := fun i => a.showAt (x i)

abbrev arrayHom (w c) : BoundedLatticeHom (a.scorecard w c) (a.cord w c) where
  toFun := a.array
  map_top' := funext fun i => (a.dial w c i).set.map_top'
  map_bot' := funext fun i => (a.dial w c i).set.map_bot'
  map_inf' x y := funext fun i => (a.dial w c i).set.map_inf' (x i) (y i)
  map_sup' x y := funext fun i => (a.dial w c i).set.map_sup' (x i) (y i)

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
variable {a} {Z : D} (p : a.Harbor Z)

namespace Harbor

def gallery (w c) : RankLimit U (a.fields w c) (fun _ => 1) (Studio.cut Z w c) where
  toBoundedLatticeHom := (p.lim w c).toBoundedLatticeHom.comp (a.arrayHom w c)
  nonneg := Eventually.of_forall fun _ => zero_le_one
  tendsto_rk' x := (p.rank (a.array x)).congr fun i => a.showAt.rk_apply (x i)

abbrev land := p.exhibit.land

lemma land_record (x : ∀ i, a.venue w c i) :
    p.land w c x = p.gallery w c (fun i => a.record (x i)) :=
  congrArg p.q (funext fun i => (a.show_record (x i)).symm)

end Harbor

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
