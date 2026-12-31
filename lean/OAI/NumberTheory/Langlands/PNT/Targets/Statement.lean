module

public import OAI.NumberTheory.Langlands.FinPlace.OverPrime
public import OAI.NumberTheory.Langlands.HeckePNT
public import OAI.NumberTheory.Langlands.PNT.PicardNet.Picard
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Paper 1: fixed-field prime estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.Targets

open Langlands

open _root_.Filter Topology _root_.MeasureTheory
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

def Split (p : Nat.Primes) : Prop :=
  (FinPlace.placesOver F p).card = Module.finrank ℚ F

variable {F}

/-- True = negative. -/
def stamped (neg : Bool) (v : FinPlace F) : PicZero F :=
  if neg then (PicZero.prime v)⁻¹ else PicZero.prime v

/-- Mertens sum estimate over a selection. -/
def Mertens (s : Set (FinPlace F)) : Prop :=
  ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    |(∑ v ∈ (ideals F).through X, if v ∈ s then Real.log v.q / v.q else 0) -
      Real.log X| ≤ C

/-- Vague convergence of a moving family of discrete sums on real tests.
We use the weights log(q)/q. Input `w` incorporates additional weights;
limit measure `μ` scaled by `d`. Includes well-definedness on the tests. -/
def Vague {G E : Type} [TopologicalSpace G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (marks : ℝ → FinPlace F → G) (w : FinPlace F → E) (μ : Measure G) (d : E) : Prop :=
  ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
    let val (t : ℝ) (v : FinPlace F) := (Real.log v.q / v.q * f (marks t v)) • w v
    (∀ t, (Function.support (val t)).Finite) ∧ Integrable f μ ∧
    Tendsto (fun t => ∑' v, val t v) atTop (𝓝 ((∫ x, f x ∂μ) • d))

def Meter (G : Type) [TopologicalSpace G] [Group G] [CompactSpace G] : Prop :=
  ∃ e : G → C(G,ℝ), IsEmbedding e ∧
    ∀ a x y : G, dist (e (a*x)) (e (a*y)) = dist (e x) (e y)

def Hit (neg : Bool) (d : PicZero F → PicZero F → ℝ) (s : Finset Nat.Primes) : Prop :=
  ∃ u : ℝ → PicZero F → FinPlace F,
    (∀ t c, Split F (u t c).p ∧ (u t c).p ∉ s) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ c,
      |Real.log (u t c).q - t| + |d (stamped neg (u t c)) c| < ε

variable (F)

/-- Fixed-field results of Paper 1 final subsection. -/
structure Results : Prop where
  split [IsGalois ℚ F] (v : FinPlace F) :
    Split F v.p ↔ v.absRamIdx = 1 ∧ v.q = v.p.val
  compact : CompactSpace (PicZero F)
  borel : BorelSpace (PicZero F)
  haar : ∃ μ : Measure (PicZero F), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ
  meter : letI := compact; Meter (PicZero F)
  prime (χ : HeckeChar F) (un : χ.IsUnitary)
      (exclude : ∀ τ : ℝ, τ ≠ 0 → χ ≠ HeckeChar.normPow F (Complex.I * τ)) :
    let b : ℂ := if χ = 1 then 1 else 0
    Vague (fun t v => Real.log v.q - t) χ.atPrime volume b ∧
    Tendsto (fun X : ℝ => X⁻¹ • (ideals F).theta χ.atPrime X) atTop (𝓝 b)
  mertens : Mertens (Set.univ : Set (FinPlace F))
  mertens_split [IsGalois ℚ F] : Mertens {v : FinPlace F | Split F v.p}
  net [IsGalois ℚ F] (neg : Bool)
      (μ : Measure (PicZero F)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    Vague (fun t v => (Real.log v.q - t, stamped neg v))
      (fun v => if Split F v.p then (1 : ℝ) else 0) (volume.prod μ) 1
  hit [IsGalois ℚ F] (neg : Bool) (d : PicZero F → PicZero F → ℝ)
      (hd : Continuous (Function.uncurry d)) (diag : ∀ c, d c c = 0)
      (s : Finset Nat.Primes) :
    Hit neg d s

end OAI.NumberTheory.Langlands.PNT.Targets
