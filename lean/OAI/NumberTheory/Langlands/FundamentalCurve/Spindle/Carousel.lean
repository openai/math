module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Poster
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RouteFee

/-!
# Row reading; words in arbitrary channels including broadcast
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Entangle MeasureTheory Reactor
variable {Λ : Type} {w : Tree}

namespace LeafBox

def quad (g : Mat3) (u : Plane) :=
  g 0 * u 0^2 + g 1 * u 1^2 + g 2 * (2 * u 0 * u 1)

lemma quad_std (g : Triple) (u) : quad (Camera.standard g) u = diag g u := by
  simp [quad, Camera.standard, diag,form]; ring

def atRow (j : w.pos) (k : Fin 2) : w.channel := (j,k)

def print (x : LeafBox Λ w) : Test w.channel →ₗ[ℝ] ℝ :=
  ∑ j, (read3 (x.2 j)).comp (cutback (atRow j))

variable (x : LeafBox Λ w)

lemma print_eq (A) : x.print A = ∑ j, read3 (x.2 j) (cutback (atRow j) A) := by
  simp [print]

set_option backward.isDefEq.respectTransparency.types false in
lemma print_zero (u) : x.print (probe 0 u) = ∑ j, quad (x.2 j) (u ∘ atRow j) := by
  simp only [print_eq,cutback_probe,read3_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [probe_apply, quad, Matrix.vecMulVec]; ring

lemma print_one (u) : x.print (probe 1 u) = 0 := by
  simp [print_eq,cutback_probe,read3_apply,probe_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma print_sym (A) : x.print (sym A) = x.print A := by
  simp only [print_eq,cutback_sym,read3_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sym]; ring

set_option backward.isDefEq.respectTransparency.types false in
lemma repeat_test (Y) : x.print (Ledger.repeatTest w Y) = read3 x.g Y := by
  simp [print_eq,read3_apply,g,Finset.sum_mul,Finset.sum_add_distrib,Ledger.repeatTest,
    cutback,atRow]

end LeafBox

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I}  {H : S.Horizons}

variable  {J : Type} [Fintype J]



abbrev canvas (U : UFrame I) (p : Phase M w) := (still U p).beam

abbrev settings (U : UFrame I) (p : Phase M w) (f : w.channel → J) : Beam M U w J where
  angle := still U p
  aim := {
    toFun := fun x => x ∘ f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

abbrev broadcast (M) (U : UFrame I) (w) : Beam M U w (Fin 2) :=
  settings U 1 Prod.snd

namespace Camera
variable (a : Camera U Λ H) (p : Phase M w) (f : w.channel → J)

lemma formatted (A i) :
    a.aim (canvas U p) (cutback f A) i = a.aim (settings U p f) A i :=
  cutback_focus f (a.frame (canvas U p) i) (a.frame (settings U p f) i) id (fun _ => rfl) A

lemma pre_format (c i K A) :
    (a.pre (canvas U p) c i).deg K (cutback f A) = (a.pre (settings U p f) c i).deg K A := by
  unfold pre
  rw [Sleeve.Lined.income, Sleeve.Lined.income]
  rw [show M.focus _ (cutback f A) = _ from a.formatted p f A i]

abbrev θ (b : Beam M U w J) (c i) := (a.pre b c i).θ (a.chain w c i)

lemma θ_format (c i j A) :
    a.θ (canvas U p) c i j (cutback f A) = a.θ (settings U p f) c i j A := by
  simp [θ,Chart.θ,pre_format]

set_option backward.isDefEq.respectTransparency.types false in
lemma high_format (c i j A) :
    (a.high (canvas U p) c i).deg j (cutback f A) = (a.high (settings U p f) c i).deg j A := by
  change ((a.pre _ _ _).grade _ (a.qualified _ c i).reg).deg _ _ =
    ((a.pre _ _ _).grade _ (a.qualified _ c i).reg).deg _ _
  simp [Chart.grade,Chart.pi,Chart.cell,Chart.slice,a.pre_format]

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
