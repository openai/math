module

public import OAI.Yamabe.Surgery.ToricCorner.Rectangle
public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic
public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalPair

namespace OAI

/-!
Bounds for the metric and calibration on the toric corner sectors.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Matrix
open Filter Topology

namespace Yamabe.Surgery.ToricCorner

/-- Rectangle with upper metric coefficient control on a slightly enlarged strip,
expressed using the original recipe in that coordinate order. -/
def BadZone (C S R D : ℝ) (s : Sector) (f : Vec → MetricCoefficients) (p : Vec) : Prop :=
  ∃ w : ℝ, Rectangle S R D s.x.pace (p 0) (p 1) w ∧
    ∀ q : Vec, 0 ≤ q 0 → p 1 / 3 ≤ q 1 → q 1 ≤ 3 * p 1 → (f q).matrix 0 0 * w ^ 2 ≤ C

/-- Pointwise assertions in a sector, including validity as smooth germs.
Only x radial and angle are recorded: use twice via swap. -/
structure SectorPoint (C R D : ℝ)
    (s : Sector) (f : ℝ → Vec → MetricCoefficients) (p : Vec) : Prop where
  good : (f D p).IsPositive
  smooth : ∀ᶠ z in 𝓝 (D, p), ContDiffAt ℝ ∞ (Function.uncurry f) z
  weight_lower : C⁻¹ ≤ (f D p).weight
  weight_upper : (f D p).weight ≤ C
  curl_le : normalizedCurl (f D) p ≤ 1 / 1000000
  defect_le : defectNorm (f D) p ≤ C
  grad_le : logWeightGradientNorm (f D) p ≤ C
  radial : (f D p).matrix 0 0 * (p 0)^2 ≤ C
  angle : p 0 ≤ 1 → ((f D p).matrix⁻¹) 0 0 ≤ C

  exceptional : s.exceptional = true → f = fun _ => pairPinchedCollar (thin R 1)

/-- Toric metric for the glued blocks. -/
structure SectorConditions (C S R ε δ : ℝ) (f : Sector → ℝ → Vec → MetricCoefficients) : Prop where
  point (D : ℝ) {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1) :
    SectorPoint C R D s (f s) p
  classify (D : ℝ) {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1) :
    (normalizedCurl (f s D) p ≤ ε ∧ defectNorm (f s D) p ≤ ε) ∨
    BadZone C S R D s (f s D) p ∨
    BadZone C S R D s.swap (f s.swap D) (switch *ᵥ p)

  regular {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1) :
    ∀ᶠ z in 𝓝 p, ∀ D, (f s D z).IsPositive ∧ ContDiffAt ℝ ∞ (Function.uncurry (f s)) (D,z)
  plain {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1)
      (edge : δ ≤ p 1 ∨ (s.x.pace = .special ∧ thin R (0.55*S) ≤ p 1)) :
    ∀ᶠ z in 𝓝 p, ∀ D, f s D z = s.x.seam.plain (s.x.pace.base S R) z

  swap {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1) :
    ∀ᶠ z in 𝓝 p, ∀ D, f s D z = pullCoord switch (f s.swap D) z
  fits {s t : Sector} {p : Vec} (hs : s.Valid) (ht : t.Valid)
      (match_seam : s.Fits t) (x : p 0 = 0) (y : 0 ≤ p 1) :
    ∀ᶠ z in 𝓝 p, ∀ D, f s D z = pullCoord s.x.seam.bend.cross (f t D) z

def ToricConstruction : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (S ε δ : ℝ), 100 ≤ S → 0 < ε → 0 < δ →
      ∀ᶠ R in atTop, ∃ f, SectorConditions C S R ε δ f

end Yamabe.Surgery.ToricCorner

end

end

end OAI
