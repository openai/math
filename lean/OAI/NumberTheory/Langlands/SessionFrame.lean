module

public import OAI.NumberTheory.Langlands.Panel.Session
public import OAI.Geometry.Langlands.Frame
public import OAI.NumberTheory.Langlands.StairStripe

/-!
# Support of macroscopic row- and column-frames

Macroscopic consequence of the staircase lemma for stripes. In either orientation
(row line or column cohyperplane), if a frame produces the individual readings
after adding a common stripe endpoint, then we have frame support with auxiliary
point given by the stripe, oriented appropriately (a choice; all such work).
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands

namespace StairSide

variable {Ω X : Type}

/-- Source endpoint: for line frames, the bare prefix;
for cohyperplane frames, the full reading of the stripe. -/
def start (dir : StairSide) (s : Stripe Ω X) : Reading Ω :=
  match dir with
  | .line => s.base
  | .col => s.full

/-- Other endpoint. -/
def finish (dir : StairSide) (s : Stripe Ω X) : Reading Ω :=
  match dir with
  | .line => s.full
  | .col => s.base

end StairSide

namespace Panel.Session

open ArithmeticGeometry.Langlands Geometry.Langlands

class FrameAPI : Prop where
  /-- Stripe support inequality. Take `dir = .line` or `dir = .col`. -/
  support {τ : Type} {U : UFrame τ} {Ω : τ → Type}
      [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
      {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (S : Session U Ω) (dir : StairSide)
      {ι : Type} [Fintype ι]
      {n k : τ → ℕ} {κ : τ → Type} [∀ i, Finite (κ i)]
      {δ : ι → τ → Type} [∀ j i, Finite (δ j i)]
      (s : ∀ i, Stripe (Ω i) (κ i → ι → Word K (n i)))
      (L : ∀ j, S.Layouts (δ j))
      (r : ∀ j i, δ j i → ι → K)
      (hk : Tendsto (fun i => (S.P i).rate * Nat.card (κ i) * k i) U.f (𝓝 0))
      (hs : S.Mild (fun i => (s i).full.point))
      (hL : ∀ j, S.Clean (L j))
      (hr : ∀ᶠ i in U.f, ∃ f : ι → ι → K, ApproxBasis f (k i) ∧
        ∀ j a, dist (r j i a) (f j) ≤ (((resChar K).val : ℝ) ^ (k i + 1))⁻¹)
      {x : ι → S.Flag} {J : S.Flag}
      (hx : ∀ j, coneAdd (x j) (S.book (fun i => (dir.start (s i)).point)) =
        S.eval (L j) (fun i a => ((s i).along dir (Word.redVec (n i) (r j i a))).point))
      (hJ : coneAdd (S.book (fun i => (dir.finish (s i)).point)) J =
        S.book (fun i => (dir.start (s i)).point)) :
      FrameSupport x J

end Panel.Session
end OAI.NumberTheory.Langlands
