module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficients
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Hull
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificate

/-!
# Arrays in the amplified small space

*Arithmetic estimates* §12. We work with direct arrays specified by *column values*,
one point per choice j of index sequence through the array. Includes
choices not from continuous families. Two layers control coherence:

1. `StageSpool`: a simultaneous certificate in Hall (on the nose, not
   just approximately);
2. `ArrayOf`: on the complete amplification space, by closure.

Array comparisons hold for *any* such arrays; in addition we have
existence and exact formulas for continuous families from any compact
metric space. Identification with actual presentation sums is in
a separate result.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Supply

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
open Batch Filter Topology Pitch.Stock

variable {c : Pitch F} {s : c.Stock}
variable {X Y : Safe F.C.mood}

/-- A spooling certificate, viewed in Hall. -/
def StageSpool (A : Safe F.C.mood) (x : Index A.toReg → Hall F.C X)
    (y : Hall F.C (A ◇ X)) : Prop :=
  DigitRing A (fun j => (x j).toCell) y.toCell

def Strict (A : Safe F.C.mood) (x : Index A.toReg → s.P X) (y : s.P (A ◇ X)) : Prop :=
  ∃ t : s.Tray, ∃ f g, StageSpool A f g ∧
    x = (fun j => s.place t (f j)) ∧ y = s.bends t g

/-- The array relation: simultaneous uniform approximation (columnwise
and in the array space), using strictly certified arrays. -/
def ArrayOf (A : Safe F.C.mood) (x : Index A.toReg → s.P X) (y : s.P (A ◇ X)) : Prop :=
  Hull (Strict A) x y

universe u

structure ArrayLaws (s : c.Stock) (A X : Safe F.C.mood) : Prop where
  solo {f : _} {g} (h : StageSpool (X := X) A f g) :
    ArrayOf A (fun j => s.solo (f j)) (s.solo g)
  unique {x} {y y' : s.P (A ◇ X)} :
    ArrayOf A x y → ArrayOf A x y' → y = y'
  le {x x'} {y y' : s.P (A ◇ X)} :
    ArrayOf A x y → ArrayOf A x' y' → (∀ j, x j ≤ x' j) → y ≤ y'
  dist_le {x x'} {y y' : s.P (A ◇ X)} {h : ℝ} :
    ArrayOf A x y → ArrayOf A x' y' → (∀ j, dist (x j) (x' j) ≤ h) → dist y y' ≤ h
  sup {x x'} {y y' : s.P (A ◇ X)} :
    ArrayOf A x y → ArrayOf A x' y' → ArrayOf A (fun j => x j ⊔ x' j) (y ⊔ y')
  inf {x x'} {y y' : s.P (A ◇ X)} :
    ArrayOf A x y → ArrayOf A x' y' → ArrayOf A (fun j => x j ⊓ x' j) (y ⊓ y')
  shift {x} {y : s.P (A ◇ X)} (r : ℝ) :
    ArrayOf A x y → ArrayOf A (fun j => shift (x j) r) (shift y r)
  copies (z : s.P X) :
    ArrayOf A (fun _ => z) (s.copies A z)
  copies_solo (z : Hall F.C X) :
    s.copies A (s.solo z) = s.solo (hallO _ _ ⊠ z)
  copies_place (t : s.Tray) (z : Hall F.C (X ◇ t.reg)) :
    s.copies A (s.place t z) = s.bends t (hallO _ _ ⊠ z)
  copies_iso : Isometry (s.copies (X := X) A)
  support_copies (T : Set s.Tray) :
    Set.MapsTo (s.copies A) (span T X) (span T (A ◇ X))
  tensor {r u : c.Stock} (h : Couple s r u)
      {x} {y : s.P (A ◇ X)} {Y : Safe F.C.mood} (z : r.P Y) :
    ArrayOf A x y → ArrayOf A (fun j => h.tensor (x j) z) (h.attach y z)
  tensor_copies {r u : c.Stock} (h : Couple s r u)
      {Y : Safe F.C.mood} (x : s.P X) (y : r.P Y) :
    u.copies A (h.tensor x y) = h.attach (s.copies A x) y

structure CompactArrayLaws (s : c.Stock) (A X : Safe F.C.mood)
    {K : Type u} [MetricSpace K] (z : ∀ i, A i → K) : Prop where
  exists_array (f : K → s.P X) (hf : Continuous f) :
    ∃ y, ArrayOf A (pick F.b.U A z f) y
  volume {f : K → s.P X} (hf : Continuous f)
      {y} (h : ArrayOf A (pick F.b.U A z f) y) :
    Tendsto (fun i => (∑ j, vol (f (z i j))) / A.dim i) F.b.U (𝓝 (vol y))
  metric {f g : K → s.P X} (hf : Continuous f) (hg : Continuous g)
      {y y'} (h : ArrayOf A (pick F.b.U A z f) y) (k : ArrayOf A (pick F.b.U A z g) y') :
    Tendsto (fun i => (∑ j, dist (f (z i j)) (g (z i j)) ^ 2) / A.dim i)
      F.b.U (𝓝 (dist y y' ^ 2))
  support {f : K → s.P X} (hf : Continuous f) (T : Set s.Tray)
      (hne : T.Nonempty) (hdir : DirectedOn (· ≤ ·) T)
      (hs : ∀ x, f x ∈ span T X)
      {y} (h : ArrayOf A (pick F.b.U A z f) y) :
    y ∈ span T (A ◇ X)

def Comparisons : Prop :=
  ∀ {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
    {c : Pitch F} (s : c.Stock) (A X : Safe F.C.mood),
    Cheap F.W.toPace A →
    ArrayLaws s A X ∧
      ∀ {K : Type u} [MetricSpace K] [CompactSpace K] (z : ∀ i, A i → K),
        CompactArrayLaws s A X z

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
