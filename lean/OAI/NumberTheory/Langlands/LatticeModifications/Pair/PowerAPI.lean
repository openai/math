module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.CouplingAttainment

/-!
# Power theorem statement

An accelerator and engines can provide programs for any charge
coming from a sequence of sparks. Lane of application:

* Use calibration to get sparks.
* Use `PowerAPI` at the desired grid.
* If your desired charge is a multiple of a difference of such
  spark-limit charges you get `Quotes` directly.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Filter _root_.CategoryTheory
open scoped Topology

/-- Properties needed of the component rank category (besides
tensor measuredness). -/
structure Current (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  join : Law.JoinPrinciple A
  attain : Law.Attains A
  couples : Law.Couples A

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}

/-- The charge is the acceleration limit of component charges. -/
def Accel.Receives (a : Accel x K d)
    (χ : b.cat → ℝ) (ψ : ∀ i, (C i).triCat → ℝ) : Prop :=
  ∀ Y (X : K.pre.Obj), Nonempty (a.acc.untri.obj Y ≅ K.ob X) →
    Tendsto (fun i => ψ i (X.val i)) U.f (𝓝 (χ Y))

/-- Enough comparison and engine data for powering. -/
structure Accel.Wired (a : Accel x K d) : Prop where
  good : a.Good
  realizes : ∃ θ, a.Realizes θ
  engines (i) : (d i).engine.Good
  current (i) : Current (A i)

class PowerAPI [Serre.Available.{0}] : Prop where
  powered {I : Type} {U : UFrame I} [U.CI] {A : I → Ac.{0}}
      [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
      [∀ i, TensorMeasured (A i)]
      {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
      {s : Format} {b : Base (U.ranked A).cat} {x : Station b s}
      {d : ∀ i, Device (A i) s (C i).triCat}
      {a : Accel x K d} {χ : b.cat → ℝ} {ψ : ∀ i, (C i).triCat → ℝ} :
    a.Wired →
    (∀ i, Spark (d i).action (d i).price (ψ i)) →
    a.Receives χ ψ →
    Powered (stepBank U A) x χ

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
