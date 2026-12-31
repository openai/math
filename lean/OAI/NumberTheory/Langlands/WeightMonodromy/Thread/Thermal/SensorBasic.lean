module

public import OAI.NumberTheory.Langlands.Bose.Label
public import OAI.NumberTheory.Langlands.Bose.Fresh
public import OAI.NumberTheory.Langlands.Bose.Window
public import OAI.NumberTheory.Langlands.Bose.Energy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Panel

/-!
# Sensors

Present a panel on a finite label by polygon taps and a family of
observables with window exposures over that polygon. Always indexing
by **excess** profiles `f`: the total profile is body plus excess.

The notation is
* `T.sensor L B f y` multi-observation
* `T.sensorOne L B f y` one observation
* `T.body L B` zero observations

Bracket energy `logCard L * B.energy C + ∑ i, excessEnergy B C ...`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor

variable {K ι : Type} [Field K] (T : Thermal K)

/-- Fresh jointly for all price samples. -/
def Fresh (q : ℕ) {L : Type} (y : T.Tag → ι → L → K) : Prop :=
  ∀ i w, Bose.Fresh (T.p i w) (T.τ i w) q (y (T.tag i w))

/-- Fresh single observation. -/
def Slot (q : ℕ) {L : Type} (y : T.Tag → L → K) : Prop :=
  T.Fresh q (fun t (_ : Unit) => y t)

variable (L : Lab finiteKit) (B : Body)

def body : Panel T L where
  draw _ _ := labels B.base id
  fund := B.width * logCard L / 2

variable [Fintype ι]

def sensor (f : ι → ℂ → ℝ) (y : T.Tag → ι → L → K) : Panel T L where
  draw b t :=
    labels B.base id * ∏ i, window b B (fun z => B z + f i z) (y t i)
  fund := (B.width * logCard L + ∑ i, amount (f i)) / 2

def sensorOne (f : ℂ → ℝ) (y : T.Tag → L → K) : Panel T L :=
  T.sensor L B (fun _ : Unit => f) (fun t _ => y t)

@[simp] lemma sensor_zero (y : T.Tag → ι → L → K) :
    T.sensor L B (fun _ => 0) y = T.body L B := by
  simp [sensor, body]

section One

variable (f : ℂ → ℝ) (y : T.Tag → L → K)

@[simp] lemma sensorOne_zero : T.sensorOne L B 0 y = T.body L B :=
  sensor_zero T L B _

lemma sensorOne_draw (b : ℝ) (t : T.Tag) :
    (T.sensorOne L B f y).draw b t =
      labels B.base id * window b B (fun z => B z + f z) (y t) := by
  simp [sensorOne, sensor]

lemma sensorOne_fund :
    (T.sensorOne L B f y).fund = (B.width * logCard L + amount f) / 2 := by
  simp [sensorOne, sensor]

end One

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
