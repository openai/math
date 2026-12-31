module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play

/-! # Unary charts and local gate input -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow

variable {G : Ground} {A : Arena G}
variable {k : Type} [Field k] {W : Type} {P : Pool W}

namespace Shadow.Stage

variable {d : Model k P} {M : Type}

/-- Unary stage with model set the poses up to reindexing. -/
structure Unary (B : Stage (fun _ : M => d)) (s : Scores A d.R)
    (pose : G.Z → M) : Prop where
  pose_bijective : Function.Bijective pose
  bg_iff {f I} : f ∈ B.bg I ↔
    s.Strict (f (pose 1)) ∧ f (pose 1) ∈ d.onWord I ∧
      ∀ z, f (pose z) = s.tr z (f (pose 1))

end Shadow.Stage

namespace Scores

/-- Bounds of fc:stack:localize, first assertion (we will use with C
a slightly larger compact set to get a neighborhood). -/
def LocalDepth {d : Model k P} (s : Scores A d.R)
    (F U : Set G.Pt) (l t : ℝ) (g : d.Rˣ) : Prop :=
  (∀ p ∈ F, l ≤ s.depth (A.inc p) ↑g) ∧
  (∀ p, -↑t ≤ s.depth p ↑(g⁻¹)) ∧
  ∀ p ∉ A.inc '' U, 0 ≤ s.depth p ↑(g⁻¹)

/-- Bounds of fc:stack:localize, second assertion. -/
def ProfileDepth {d : Model k P} (s : Scores A d.R)
    {S : Set G.Pt} (h : S → ℝ) (ε : ℝ) (g : d.Rˣ) : Prop :=
  (∀ p : S, h p ≤ s.depth (A.inc p) ↑g ∧
    (-(h p + ε : ℝ) : EReal) ≤ s.depth (A.inc p) ↑(g⁻¹)) ∧
  ∀ p ∉ A.inc '' S, 0 ≤ s.depth p ↑(g⁻¹)

/-- Single-row gates in the pool. -/
class Gates (d : Model k P) (s : Scores A d.R) : Prop where
  localGate {F U : Set G.Pt} {l t : ℝ} :
    IsCompact F → IsOpen U → F ⊆ U → 0 < l → l < t →
      ∃ (i : P.I) (g : d.Rˣ), ↑g ∈ d.onWord {i} ∧ s.Strict ↑g ∧ s.LocalDepth F U l t g
  profileGate {S : Set G.Pt} {h : S → ℝ} {ε : ℝ} :
    IsCompact S → IsOpen S → Continuous h → (∀ p, 0 ≤ h p) → 0 < ε →
      ∃ (i : P.I) (g : d.Rˣ), ↑g ∈ d.onWord {i} ∧ s.Strict ↑g ∧ s.ProfileDepth h ε g

export Gates (localGate profileGate)
