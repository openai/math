module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Mantle

/-!
# Kiln tests

Low hypotheses and conclusions for the gate construction
through yearly plates.

* `Evaporates`: coupon estimate required only on plain packets
* `Kiln`: the underlying station
* `Coal`: plain singleton with a Swell witness
* `Red`: yearly lights at a slit
* `Tan`: gate tester, warm on every commonly stamped packet under a width-ratio
  loss (no movement of the satellite packet necessary)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Sponge Sweep Bench Cuisine Iris Supply Filter
open scoped Ac

variable {I C : Type} {M : Machine I} {l q : Lamps M}

structure Coal (M : Machine I) (s : Station I) (m : I → Marker)
    (x : Qty) (a : ℝ) (X : Batch M.N) : Prop where
  fuel : ∃ A, Amber s x A m ∧ Nonempty (Labels M A X)
  swell : ∃ u, Swell M s x X u m a

variable [GeneralizedBooleanAlgebra C] [Serre.Available.{0}]

/-- Ignition for given plain packets on a common marker. -/
def Coalfire (s : Station I) (r : Recipe s.U q C) (Ω : C) (S T : Finset ℕ) (x y : Qty)
    (t δ : ℝ) : Prop :=
  ∀ {a b X Y} (m : I → Marker), 0 < b →
    (∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i)) →
    Coal M (s.onSlots S) (Slots.markers m S) x a X →
    Coal M (s.onSlots T) (Slots.markers m T) y b Y →
      Ignites (fusion M X Y) (r.k (x+y) _ Ω) (t * len _ (meal s.U q Y)) δ

def Evaporates (s : Station I) (o : C → ℝ → Plate q)
    (r : Recipe s.U q C) (wide : Qty → Prop) (Ω : C) : Prop :=
  ∀ {x X u m a}, wide x → Swell M s x X u m a →
    (∀ᶠ i in s.U.f, ∀ j, (word ((X i).term j)).Plain) →
    ∀ hz : Fits s.U q X, Dwindles Ω (r.k x _ Ω) (coupon hz (penny M X) o)

structure Kiln (s : Station I) (S T : Finset ℕ)
    (q : Lamps M) (L R : Qty → ℝ) : Prop where
  bisects : Bisects s S T
  ne : (s.F.onSlots S).Nonempty
  ne' : (s.F.onSlots T).Nonempty
  pad : s.pad = 0
  left : Mantle (s.onSlots S) q
  right : Mantle (s.onSlots T) q
  pays : Worthy (s.onSlots S) q L
  pays' : Worthy (s.onSlots T) q R
  fits {x X u m a} : Swell M s x X u m a → Fits s.U q X

def Red (U : UFrame I) (k : BeamTest l C) (o : C → ℝ → Plate q)
    (t : Scalar (bowl U q).C) : Prop :=
  ∃ d f, Lights U k o d f ∧
    (∀ᶠ i in U.f, ∀ X,
      let v := (q i).eval X
      rk ((f i).app v).range = (d/k.W) * len _ v) ∧
    beamCast U _ f = t

variable {s : Station I} {h : Hearth s.U q}

/-- Width room to shine at an increased error by inserting a plain extension. -/
def Rim (F : Face) (H y : Qty) (wide : Qty → Prop) (L : Qty → ℝ) (δ ε : ℝ) (x : Qty) : Prop :=
  ∃ z : ℚ, 0 < z ∧ F.White (z • H - x) ∧ wide (z • H + y) ∧ δ * L (z • H) ≤ ε * L x

/-- Gate tester in the step, with flame on the fusion kernel. -/
def Tan (w : h.setting.Watts) (S : Finset ℕ) (r : Recipe s.U q C) (Ω : C)
    (slits : Set (Scalar (bowl s.U q).C)) (target : Qty → Prop)
    (y : Qty) (stamp : I → Marker) (Y : Batch M.N) (price error : ℝ) : Prop :=
  ∃ hy, ∃ p : Bulb (wick h (x := Y) hy),
    Thread.wt p.lamp = 1 ∧ Thread.wt p.dress = price⁻¹ ∧
      ∀ t ∈ slits, ∀ x, target x →
        ∀ {a X u}, Swell M (s.onSlots S) x X u stamp a →
          Warm w p error t X (r.k (x+y) _ Ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
