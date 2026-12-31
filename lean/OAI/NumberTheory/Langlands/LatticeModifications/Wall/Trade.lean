module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarSurvey
public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.SamplingBooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Dome tape and sampler target

The horizontal argument `waves` is the line contribution per
**signed** width on each *central* panel, i.e. in units of
`panelPrice`. The doubled wave uses the sum of the two slots'
signed widths.

Mass normalization here is Crop normalized, i.e. includes
a reciprocal factorial of its dimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {D : Setting R} {f : Fan S}

def Duo.sumWave (w : S.duo.Panel → ℝ) (j : S.Panel) : ℝ :=
  w ⟨(false,j.1),j.2⟩ + w ⟨(true,j.1),j.2⟩

namespace Dome

variable (P : Dome D f)

abbrev Pic := EPicR P.M.special.gd

def gradient (waves : (S.Panel → ℝ) → P.Pic)
    (w : S.duo.Panel → ℝ) (j : ℝ) (d : P.Fees) : P.Pic :=
  waves (sumWave w) + j • P.xi - P.M.cl d

variable (waves : (S.Panel → ℝ) → P.Pic) (e : Season f F)

/-- Candidacy as a tape. Offered in the short collar. With
a uniform gate clearance. -/
def Job (G : P.Pic) (Φ : P.Fees) (δ : ℝ)
    (a : D.Stone) (m : ℝ) (v : e.Pair → ℝ) : Prop :=
  (∃ w j d b u,
    G - P.gradient waves w j d ∈ P.M.special.gd.weak ∧
    0 < b ∧ e.C.duo.Wavy b w u ∧
    ∀ x ∈ e.here, v x = clip m (u x - ↑(P.fare e a j d x))) ∧
  (∀ x ∉ e.here, v x = m) ∧
  ∀ x, v x < m → e.shortfall x ≤ 3 * e.radius / 4 ∧
    δ ≤ P.survey e a x Φ

def booth (G : P.Pic) (Φ : P.Fees) (δ : ℝ) :
    Booth D.plaques e.Pair where
  ball := e.C.duo.ball
  safe _ _ _ := True
  tape := P.Job waves e G Φ δ

def index (C : Farm.Crop P.M) (G : P.Pic) (Φ : P.Fees) : ℝ :=
  C.dim.factorial * ∑ i, if 0 < (C.row i).eval Φ then C.load G i else 0

def Trades (C : Farm.Crop P.M) (wt : PlaqueRoot D.plaques → ℝ) : Prop :=
  ∀ G ∈ P.M.special.gd.positive, ∀ Φ, ∀ δ > 0, ∀ ε > 0,
    (P.booth waves e G Φ δ).Sellable (VG F.K) wt C.dim (P.index C G Φ + ε)

end Dome
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
