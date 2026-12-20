/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Transit
public import OAI.NumberTheory.RankCircuits.Freeze.Beacon
public import OAI.NumberTheory.RankCircuits.Tunnel.Witness

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck VF Harp

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]

def Embark (x : z.High.Pt) :=
  ∃ X, z.High.Projects X x ∧ X.box amplitude ∧ highCost z X =ₐ[2] 0

namespace Course

variable (C : Course z)

/-- Mark, before placement. -/
def brand : z.High.Aut := atSlot hiSlot (z.main.vert (C.beltMat C.base))

def stamping (v : Dot z.E → ℤ) (t : Pick z.E) : Loss z.High :=
  gS.res ((2*C.eta)⁻¹) • Loss.owe (C.radio.dock hiSlot (by trop)
    (plain z (test C.base (idir v) t))) 0

/-- A point with specifiable energy caps. -/
def PlatesAt (x : z.High.Pt) (J : Dot z.E → ℝ) :=
  ∀ i t, Blue t → C.stamping (Pi.single i 1) t x ≤ₐ[2] gS.ofReal (J i)

/-- Standard Dot fit, horizontal reads. -/
structure Album (Y : Panel (Dot z.E) → z.High.Pt) : Prop where
  mirror : Mirror Y
  free (p) : Embark (Y p)
  calibrates (v : Dot z.E → ℤ) : v ≠ 0 → ∀ t, Blue t →
    Calibrated Y (fun i => v i) (C.stamping v t)

def Marked (x : z.High.Pt) (cost : ℝ) :=
  ∃ X y, z.High.Projects X y ∧ X.box amplitude ∧
    highCost z X ≤ₐ[2] z.main.G.ofReal cost ∧ (y.d (C.brand x)).val ≺ (Q 2100)⁻¹

end Course

structure Turntable (z : Archive) : Prop where
  rough (C : Course z) {x J} :
    Embark x → C.PlatesAt x J → C.Marked x (2^z.E.r * ∑ i, J i)
  sharp (C : Course z) {Y} (fit : C.Album Y) (p : Panel (Dot z.E)) (d : p.Diagonal) {x} :
    Embark x → x.d (Y p) ≺ 1 → C.PlatesAt x (fun i => p.price (Pi.single i 1)) →
    C.Marked x p.swap.charge

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
