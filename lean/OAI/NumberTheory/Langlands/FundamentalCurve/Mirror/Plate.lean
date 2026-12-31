module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Par
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album

/-! The mirror stop policy.
A token identifies a sequence of plates, i.e. choices of a pair
of probes (an isotope plane) in backing grids on a Sheet,
with a scale denominator. A ride authorizes a flag and labels if
along each integer direction the strike prices on these plates
approach the rates predicted by the labels, with bounded overall
variance cost.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}



abbrev Axis2 := Fin 2 → ℤ

def way (p : Axis2) : Plane := fun i => p i

structure Plate (W : Bank N) (s : Sheet S X) where
  a : Mantle Axis2 s
  n : ℤ
  backed : a.Backed W
  iso : a.Iso
  ne : n ≠ 0

instance (d : Plate W s) : NeZero d.n := ⟨d.ne⟩

abbrev Plate.par (d : Plate W s) := d.a.room.par d.n

abbrev Roll (W : Bank N) (s : Sheet S X) := ℕ → Plate W s

def Rides (r : Roll W s) {n : ℕ} (F : FlagChain (Sb X) n) (t : Fin n → Triple)
    (w : Plane → ℝ) :=
  (∀ x, 0 ≤ w x) ∧
  ∀ p, ∃ (f : ℕ → Fin n → ℝ) (c : ℕ → ℝ),
    Tendsto f atTop (𝓝 (fun i => diag (t i) (way p))) ∧

    Tendsto c atTop (𝓝 (w (way p))) ∧
    ∀ k, Bill ((r k).par p) F.lo F.hi (f k) (c k)

variable (S) in
@[instance_reducible] def catalog (W : Bank N) : Album S where
  Token := Roll W
  rides r := Rides r

variable (S) in
def Change (W : Bank N) :=
  ∀ j, ∃ (X : C) (s : Sheet S X) (r : Roll W s),
    (catalog S W).Coin r 0 ∧ (catalog S W).Coin r (Pi.single j 1)

lemma Plate.rides (d : Plate W s) {n} {F : FlagChain (Sb X) n} {t : Fin n → Triple}
    {w : Plane → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ p, Bill (d.par p) F.lo F.hi (fun i => diag (t i) (way p)) (w (way p))) :
    Rides (fun _ => d) F t w :=
  ⟨hw,fun _ => ⟨_,_,tendsto_const_nhds,tendsto_const_nhds,fun _ => h _⟩⟩


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
