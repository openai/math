module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Anchor
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Valid

/-!
# Venue settings and uniform-integrability interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend

/-- Common parameters during world maximization. -/
structure Fixture (L : ℝ) where
  D : ℝ → ℕ
  a : Program L

variable {L : ℝ}

/-- Valid ambient for tape paints; with designated common thresholds
and an anchor *existence* invariant pinned by broad slope laws. -/
structure Venue (f : Fixture L) where
  B : Base
  good : B.Good f.D
  anchor : ∃ T : ETape B.P L, Anchor f.a T

variable {f : Fixture L}

instance (v : Venue f) : v.B.Valid := v.good.valid

lemma Venue.seed (B : Base) [B.Valid]
    (T : ETape B.P L) (h : T.Valid) (h1 : T.mult = 1) :
    ∃ (f : Fixture L) (v : Venue f), v.B = B := by
  obtain ⟨D,hD⟩ := Base.Valid.exists_good (B := B)
  obtain ⟨a,ha⟩ := exists_anchor h h1
  exact ⟨⟨D,a⟩, ⟨B,hD,T,ha⟩, rfl⟩

def logMove (d : ℝ) (X : Box L) : Box L :=
  ⟨X.band.shift d, X.age, X.pos⟩

/-- Interface needed for compactness of venue-hosted paint tests. -/
class VenueAPI : Prop where
  /-- At strict broad evaluations, both kernel and quotient slope laws respect
  log-frequency translation. -/
  shift (B : Base) [B.Valid] {L : ℝ} (T : ETape B.P L) (h : T.Valid)
    (d : ℝ) (X : Box L) (w : ℝ)
    (h₀ : X.mass < w) (h₁ : (logMove d X).mass < w) (x : ℝ) :
    ((T.S (logMove d X) w).tiltSup [] (Real.exp d * x) =
      (Real.exp d : EReal) * (T.S X w).tiltSup [] x) ∧
    ((h.coda h₁).tiltSup [] (Real.exp d * x) =
      (Real.exp d : EReal) * (h.coda h₀).tiltSup [] x)
  /-- Uniform price across venues. -/
  price {L : ℝ} (f : Fixture L) :
    ∃ c, ∀ (v : Venue f) (T : ETape v.B.P L), T.Valid → T.Cheap c
  /-- UI across venues: all slot bundles and broad evaluation quotients. -/
  smooth {L : ℝ} {f : Fixture L} {I : Type} (U : UFrame I) [U.CI]
    (v : I → Venue f) (T : ∀ i, ETape (v i).B.P L) :
    (∀ i, (T i).Valid) → (∀ i, (T i).mult = 1) → Smooth U T

end OAI.NumberTheory.Langlands.GaloisReciprocity
