module

public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir
public import OAI.NumberTheory.Langlands.LatticeModifications.Vibe
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta

/-!
# Oscillator switches

Chords defining oscillator switches by signed cash (= minus-Busemann)
secants. Input to the lower mesh estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open EN Real

variable {Leg : Type} {c : ClockData Leg}
  {K : LabelKit} {R : RateAtlas K} {G : Geo K}

structure Chord (X : Type*) [MetricSpace X] where
  b : X
  plus : X
  minus : X
  offset : ℝ

namespace Chord
variable {X : Type*} [MetricSpace X] (C : Chord X)
def d := dist C.plus C.b

structure Good : Prop where
  mid : interp C.minus C.plus (1/2) = C.b
  pos : 0 < C.d

def Pos (u a : ℝ) (ξ : Tits X) : Prop :=
  C.d * (u + C.offset) ≤ a * Rates.beta ξ C.b C.plus

def Neg (u a : ℝ) (ξ : Tits X) : Prop :=
  C.d * (u - C.offset) ≤ a * Rates.beta ξ C.b C.minus

end Chord

abbrev osc (h : Chassis c) (i : c.Osc) : h.ScannerRow := .inr (some i)

variable {I : Type} {h : Chassis c} {m : Micro}

abbrev Index (n : I → ℕ) := ∀ i, Fin (n i + 1)

structure Switch (h : Chassis c) (R : RateAtlas K) (G : Geo K)
    (m : Micro) (n : I → ℕ) where
  axis : I ↪ c.Osc
  chord (i) : Fin (n i) → Chord (R.Family G (m.equip (h.Axis m none (osc h (axis i)))))

namespace Switch
variable {n : I → ℕ} (S : Switch h R G m n)

structure Good : Prop where
  pos (i) : 0 < n i
  chord (i l) : (S.chord i l).Good

abbrev r (i) := osc h (S.axis i)

variable [Fintype Leg] (x : Chip)

def amp (i : I) : ℝ := x.amp m * m.M * √(h.wt x m none (S.r i) / n i)

structure Fit (u : ℝ) (k : Index n) (v : Vibe R G h m none) : Prop where
  pos (i) (l : Fin (n i)) (h : l.val < (k i).val) :
    (S.chord i l).Pos u (S.amp x i) (v.row (S.r i)).dir
  neg (i) (l : Fin (n i)) (h : (k i).val ≤ l.val) :
    (S.chord i l).Neg u (S.amp x i) (v.row (S.r i)).dir

structure Mount [Fintype I] (b : State G (h.leafLab R x m none)) : Prop where
  norm : dist b 0 ^ 2 = ∑ i, ∑ l,
    h.wt x m none (S.r i) / m.M^2 / n i * dist (S.chord i l).b 0 ^ 2
  cash (v : Vibe R G h m none) :
    Rates.beta (v.voltage x).dir 0 b = ∑ i, ∑ l,
      h.wt x m none (S.r i) * x.amp m / n i *
        Rates.beta (v.row (S.r i)).dir 0 (S.chord i l).b

end Switch

def oscFactor [Fintype I] (μ : ℝ) (n : I → ℕ) : ℝ :=
  ∏ i, (2 * μ^2 * (n i + 1 : ℝ))

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter EN Real
open scoped Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {K : LabelKit} {R : RateAtlas K} {G : Geo K}
  {h : Chassis c} {m : Micro} {l : m.Leaf}

namespace Vibe

def rowVol (v : Vibe R G h m l) (x : Chip) (r : h.Row m l) :=
  (v.rowBeam x r).scale (m.M^2)

abbrev detVol (v : Vibe R G h m none) (x : Chip) :=
  v.rowVol x (.inr none)

end Vibe

namespace Mesh

/-! ## Row estimates for real coordinates `z`

Coordinates `z` include the `M*A*scan` factor, so the model voltage slope is one.

`Sharp`: approximate translation on each smooth coordinate, seen in the
tangent at zero. For lower bounds. Only small **positive** durations needed.

`Separates`: a scratch-assisted detector test, again only the tangent at zero.
For lower bound between tiles.

`Gentle`: coarse metric control of whole beams, for upper and continuity bounds.

`Caliber`: separate from the archimedean estimates: variance calibration.
-/

def detail (z : Fin h.g → ℝ) : ∀ l, h.Row m l → ℝ
  | none, .inl j => |z j|
  | none, .inr _ => 0
  | some _, _ => 0

variable (x : Chip)

def Gentle (z Z : Fin h.g → ℝ) (v w : Vibe R G h m l) : Prop :=
  ‖z - Z‖ ≤ m.M ^ (0.001 : ℝ) →
  ∀ r, dist (v.rowVol x r).dir (w.rowVol x r).dir ≤
    detail (z - Z) _ r + m.M ^ (-0.001 : ℝ)

def Sharp (z Z : Fin h.g → ℝ) (v w : Vibe R G h m none) : Prop :=
  ‖z - Z‖ ≤ m.M ^ (0.301 : ℝ) →
  ∀ j, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    |dist ((v.rowVol x (.inl j)).point t) ((w.rowVol x (.inl j)).point t) -
      t * abs (z j - Z j)| ≤ t * m.M ^ (-0.35 : ℝ)

def Separates (v : Vibe R G h m none) (s : Set (Vibe R G h m none)) : Prop :=
  s.Nonempty → ∃ A : Lab K,
    ∃ c : State G ((h.rowLab R x m none (.inr none)).prod A),
      0 < dist c 0 ∧
      ∀ w ∈ s, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist (interp 0 c t) ((w.detVol x).point t ⊗ₑ 0) ^ 2 +
          2 * t^2 * dist c 0 * m.M ^ (0.001 : ℝ)
        ≤ dist (interp 0 c t) ((v.detVol x).point t ⊗ₑ 0) ^ 2

structure Caliber (v w : Vibe R G h m l) : Prop where
  taut : v.Taut x
  same (r) : (v.row r).variance = (w.row r).variance
  small : ∑ r, (v.rowVol x r).variance ≤ m.lg⁻¹ * m.peak^2

structure Clears {A : Type*} (z : A → Fin h.g → ℝ)
    (v : A → Vibe R G h m none) : Prop where
  sharp (i j) : Sharp x (z i) (z j) (v i) (v j)
  separates (i) : Separates x (v i)
    (v '' {j | m.M ^ (0.28 : ℝ) ≤ ‖z i - z j‖})

end Mesh

end OAI.NumberTheory.Langlands.LatticeModifications
