module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.EN.Splice
public import OAI.NumberTheory.Langlands.PosReal

/-! # API specification: naturality for thermal states and splicing rates -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

/-- Calibration constants agree (including finite thermal norms). -/
structure SameConstants (G H : Geo finiteKit) (w v : ℝ) : Prop where
  cLen_eq : cLen G w = cLen H v
  c2_eq : c2 G w = c2 H v
  speed_eq : speed G w = speed H v
  thermal_eq {ι : Type} [Fintype ι] (b : Box ι) {T : ℝ} (h : 0 ≤ T) :
    dist (b.thermal G T) 0 ^ 2 / w = dist (b.thermal H T) 0 ^ 2 / v
  state_eq {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M)) {T : ℝ} (h : 0 ≤ T) :
    dist (b.state G u T) 0 ^ 2 / w = dist (b.state H u T) 0 ^ 2 / v

/-- Thermal states in the generic cone are clear, and map across
specializations isometric on the clear system. -/
structure ThermalTransfer (G : Geo finiteKit) (C : Clear G)
    (H : Geo finiteKit) (f : Solar G H) (w : ℝ) : Prop
    extends SameConstants G H w w where
  cell (b : Cell) {T : ℝ} (h : 0 ≤ T) :
    b.thermal G T ∈ C.set b.noise.lab ∧ f (b.thermal G T) = b.thermal H T
  thermal {ι : Type} [Fintype ι] (b : Box ι) {T : ℝ} (h : 0 ≤ T) :
    b.thermal G T ∈ C.set b.noise.lab ∧ f (b.thermal G T) = b.thermal H T
  state {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M)) {T : ℝ} (h : 0 ≤ T) :
    b.state G u T ∈ C.set (b.noise.lab.prod M) ∧
    f (b.state G u T) = b.state H u T

/-- Splicing thermals. -/
structure SpliceThermal {G H K : Geo finiteKit} (p : Splice G H K) : Prop where
  cell (b : Cell) {T : ℝ} (h : 0 ≤ T) :
    p.join (b.thermal G T) (b.thermal H T) = b.thermal K T
  thermal {ι : Type} [Fintype ι] (b : Box ι) {T : ℝ} (h : 0 ≤ T) :
    p.join (b.thermal G T) (b.thermal H T) = b.thermal K T
  state {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M)) {T : ℝ} (h : 0 ≤ T) :
    p.join (b.state G u T) (b.state H u T) = b.state K u T

/-- Naturality for thermal states and constants. -/
class ThermalNaturalAPI : Prop where
  transfer {G : Geo finiteKit} [IsCone G] (C : Clear G) {H : Geo finiteKit}
    (f : Solar G H) {w} :
    Basic G w → Basic H w → C.Preserved f → ThermalTransfer G C H f w
  splice {G H K : Geo finiteKit} (p : Splice G H K) {w v r} :
    Good G w → Good H v → Good K r → SpliceThermal p
  constants (g : PosReal → Geo finiteKit) (good : ∀ r, Good (g r) r.val)
    (join : ∀ r s, Nonempty (Splice (g r) (g s) (g (r+s))))
    (r s : PosReal) :
    SameConstants (g r) (g s) r.val s.val

/-- Compression respects splicing rates. -/
class SpliceAPI : Prop where
  splice {G H K : Geo finiteKit} (p : Splice G H K)
    {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit}
    {m : Msg ι B M} {J : Mark ι B D} {w v r T : ℝ}
    {x : State G D.lab} {y : State H D.lab}
    (hx : OK w m J T x) (hy : OK v m J T y) (h : Good K r) :
    OK r m J T (p.join x y) ∧
    compress m J T (p.join x y) = p.join (compress m J T x) (compress m J T y) ∧
    cost m J T (p.join x y) = cost m J T x + cost m J T y

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
