module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Innovation
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Axes

/-!
# Recovery of the center

*Arithmetic estimates* §12.3. Even on open disks (arguments of the retained
circles will be strictly interior). Phases allowed through the
indices. Units conventions as in Mesh: k,n,R interpreted in the
metric chosen; macroscopic distance divides by R / √2.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT Window Metric Filter
open SurfaceEnergy.JetCost

section
variable [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F} [Mask.Full c.m]
variable {s : c.Stock} {X : Safe F.C.mood}

def sliceAt {X : Type*} (f : ℂ → X) (d : ℝ) (z : Circle) : X :=
  f ((Real.exp (-d) : ℝ) * (z : ℂ))

structure DiskInput (S L R : ℝ) (G : ℂ → s.P X) (D : s.P X) : Prop where
  holo : WHolo G (ball 0 (Real.exp (-4 * S / 5)))
  strip : ∀ z ∈ ball 0 (Real.exp (-4 * S / 5)), Strip (G z) D (L * R)

/-- Array of samples. G in physical coordinates, d positive
sampling depth. -/
def Board.Captures (w : Board ι) (G : ℂ → s.P X)
    (d : ℝ) (τ : ι → Circle) (y : s.P (w.Belt F ◇ X)) : Prop :=
  ArrayOf (w.Belt F)
    (pick F.b.U w.all (fun i l => τ i * sample l) (sliceAt G d)) y

/-- The estimate, for this k and cutoff predicate H ≥ H₀,
0 < θ ≤ θ₀. -/
def Recovers (L C' ε βmax k H₀ θ₀ : ℝ) : Prop :=
  ∀ (H θ β S R : ℝ),
    H₀ ≤ H → 0 < θ → θ ≤ θ₀ → β ≤ βmax → S = k ^ β → 0 < R →
    0 < S ∧ S ≤ C' * k ∧
    ∀ {ι : Type} {F : Pod ι} {c : Pitch F} [Mask.Full c.m],
    HasAxes c.l.Radius →
    ∀ (s : c.Stock) (X : Safe F.C.mood)
      (G : ℂ → s.P X) (D : s.P X),
    DiskInput S L R G D →
    ∀ (w : Board ι), w.Fits k S R H θ F.b.U F.b.t →
      Batch.Cheap F.W.toPace w.all ∧
      Continuous (sliceAt G S) ∧ Continuous (sliceAt G (C' * k)) ∧
      ∀ (τ : ι → Circle),
        (∃ y, w.Captures G S τ y) ∧
        ∀ y, w.Captures G S τ y →
          √((∑ p, (dist (w.I p y) (s.copies _ (G 0)) / (R / √2))^2) / w.P) ≤
            √(∫ z, (dist (sliceAt G (C' * k) z) (G 0) / (R / √2))^2 ∂OAI.Analysis.Harmonic.circleMeasure) + ε

/-- Approximation in contracted coordinates (also recording this
intermediate result for equation K5 of the proof). -/
def GustPad (S L R : ℝ) (G : ℂ → s.P X) (D : s.P X) : Prop :=
  ∀ ρ : ℂ, ‖ρ‖ < Real.exp (-4 * S / 5) →
    ∀ ε > 0, ∃ (t : s.Tray)
      (v : Vane F.s F.p (X ◇ t.reg)) (d : Hall F.C (X ◇ t.reg)),
      Whole.Approximates (t := t) v (fun z => G (ρ * z)) ε ∧
      AmbientLattice.Good d.val ∧ dist (s.place t d) D ≤ ε ∧
      ∀ z, Through z → Strip (v.out z) d (2 * (L * R))

end

structure Recovery : Prop where
  sky : InterpolationSystem
  estimate [InterpolationSystem] (L C' ε : ℝ) : 0 < L → 0 < C' → 0 < ε →
    ∃ H₀ θ₀ : ℝ, 0 < H₀ ∧ 0 < θ₀ ∧
      ∀ βmax < 1, ∀ᶠ k in atTop, Recovers L C' ε βmax k H₀ θ₀
  approximation [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F} [Mask.Full c.m]
    (axes : HasAxes c.l.Radius) (s : c.Stock) (X : Safe F.C.mood)
    {S L R : ℝ} (G : ℂ → s.P X) (D : s.P X) :
      0 < L * R → DiskInput S L R G D → GustPad S L R G D

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
