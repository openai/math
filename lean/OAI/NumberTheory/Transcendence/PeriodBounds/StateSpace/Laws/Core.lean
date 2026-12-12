module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient

/-!
# StateSpace geometry and localization (*Arithmetic estimates* §E.1) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

open MeasureTheory

class CoreLaw : Prop where
  carrier_eq [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : carrier A t ι = AmbientSpace.padSet A t ι
  dense_localized [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : Dense {x : StateSpace A t ι | x.Localized}
  lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t ι) : x.val.Lives
  lipschitz_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) : LipschitzWith 1 (restrict B : StateSpace A t ι → _)
  caps_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) (x : StateSpace A t ι) : Arena.Caps t.l t.u (x.restrict B)
  tendsto_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (x.restrict B)) atTop (𝓝 x.val)
  tendsto_rho [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t ι) :
    Tendsto (fun n => AmbientSpace.embed t (x.rho n)) atTop (𝓝 x.val)

class CloseLaw : Prop where
  close_dist [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {a : Bond} {S : ℝ} {x : StateSpace A t ι} (h : x.Close a S) {n : ℕ} (hn : a.Ready S n)
      {B : DigitBand ι} (hB : radial n ≤ B) :
    dist x.val (AmbientSpace.embed t (x.restrict B)) ≤ 2 * a.fee n
  isClosed_close [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (S : ℝ) : IsClosed {x : StateSpace A t ι | x.Close a S}
  geoconvex_close [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (S : ℝ) : Geoconvex {x : StateSpace A t ι | x.Close a S}
  wClosed_close [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (S : ℝ) : WClosed {x : StateSpace A t ι | x.Close a S}

class LengthLaw : Prop where
  tendsto_length [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (h : x.Localized) :
    Tendsto (fun n => (radial n).len t (x.rho n)) atTop (𝓝 x.length)
  continuousOn_length [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (S : ℝ) :
    ContinuousOn length {x : StateSpace A t ι | x.Close a S}
  length_chord [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) (s : I) :
    (chord x y s).length = (1 - s : ℝ) * x.length + s * y.length
  length_wCenter [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (u : C(Circle, StateSpace A t ι)) {a : Bond} {S : ℝ} (h : ∀ z, (u z).Close a S) :
    (wCenter u).length = ∫ z, (u z).length ∂circleMeasure
  harmonic_length [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {f : ℂ → StateSpace A t ι} (hf : WHolo f (Metric.closedBall 0 1))
      {a : Bond} {S : ℝ} (h : ∀ z : Circle, (f z).Close a S) :
    (∀ z ∈ Metric.closedBall (0:ℂ) 1, (f z).Close a S) ∧
    InnerProductSpace.HarmonicContOnCl (fun z => (f z).length) (Metric.ball 0 1)

class UniformLengthLaw : Prop where
  length_rate [Digit] {ι : Type} [Finite ι] (a b : Bond) :
    ∃ c : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {S : ℝ}
        {x : StateSpace A t ι}, x.Close a S → ∀ {n}, c.Ready S n →
      ∀ {B}, radial n ≤ B → B ≤ radial (2*n) →
        |B.len t (x.restrict B) - x.length| ≤ c.fee n ∧
        ∀ y : A (Labels B), dist x.val (AmbientSpace.embed t y) ≤ b.fee n →
          |B.len t y - x.length| ≤ c.fee n

class TailLaw : Prop where
  isClosed_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (s : Tail) (j : ℤ) : IsClosed {x : StateSpace A t ι | x.Tails a s j}
  geoconvex_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (s : Tail) (j : ℤ) :
    Geoconvex {x : StateSpace A t ι | x.Tails a s j}
  wClosed_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (a : Bond) (s : Tail) (j : ℤ) :
    WClosed {x : StateSpace A t ι | x.Tails a s j}
  -- Limsup principle in per-ε, per-ribbon, cofinal form.
  split_limsup [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {s : Tail} {j : ℤ} {d : ℝ}
      (h : ∀ B : DigitBand ι, ∀ ε > 0, ∃ C, B ≤ C ∧
        ∃ y : A (Labels C), dist x.val (AmbientSpace.embed t y) ≤ ε ∧ C.Split t s j y (d + ε)) :
    ∀ B : DigitBand ι, B.Split t s j (x.restrict B) d
  close_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {a : Bond} {S : ℝ} (hx : x.Close a S)
      {j : ℕ} (hj : a.Ready S j) :
    x.Tails a .low (-(j : ℤ)) ∧ x.Tails a .high j
  close_tails_zero [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {a : Bond} (hx : x.Close a 1) :
    x.Tails a .low 0 ∧ x.Tails a .high 0
  tails_low_mono [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {a : Bond} {j k : ℤ} (h : x.Tails a .low j) (g : k ≤ j) :
    x.Tails a .low k
  tails_high_mono [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {a : Bond} {j k : ℤ} (h : x.Tails a .high j) (g : j ≤ k) :
    x.Tails a .high k

class UniformTailLaw : Prop where
  tails_close [Digit] {ι : Type} [Finite ι] (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {S : ℝ} {j k : ℤ},
      -(j : ℝ) ≤ K * max 1 S → (k : ℝ) ≤ K * max 1 S →
      ∀ {x : StateSpace A t ι}, x.Tails a .low j → x.Tails a .high k → x.Close b S
  tail_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {x : StateSpace A t ι} {j : ℤ},
      ((Tendsto (fun n => (radial n).len t (x.rho n)) atTop (𝓝 x.length)) →
        (x.Tails a .low j → x.length ≤ (AmbientSpace.step A t ι j).length + K) ∧
        (x.Tails a .high j → (AmbientSpace.step A t ι j).length - K ≤ x.length)) ∧
      (x.Tails a .low j → x.Tails a .high j → dist x.val (AmbientSpace.step A t ι j) ≤ K)
  -- Convenience estimate at localization scale S.
  close_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
      |x.length| ≤ K * max 1 S ∧
      dist x.val (AmbientSpace.step A t ι 0) ^ 2 ≤ K * max 1 S

/-- Both the distribution-sized (Type 1) and low-universe (Type) versions. -/
class BaryLaw : Prop where
  length_bary [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {Ω : Type 0} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {u : Ω → StateSpace A t ι} (hu : SurfaceEnergy.IsL1 μ u) {a : Bond} {S : ℝ}
      (h : ∀ᵐ z ∂μ, (u z).Close a S) :
    (SurfaceEnergy.bary μ u).Close a S ∧ Integrable (fun z => (u z).length) μ ∧
    (SurfaceEnergy.bary μ u).length = ∫ z, (u z).length ∂μ
  length_bary1 [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {Ω : Type 1} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {u : Ω → StateSpace A t ι} (hu : SurfaceEnergy.IsL1 μ u) {a : Bond} {S : ℝ}
      (h : ∀ᵐ z ∂μ, (u z).Close a S) :
    (SurfaceEnergy.bary μ u).Close a S ∧ Integrable (fun z => (u z).length) μ ∧
    (SurfaceEnergy.bary μ u).length = ∫ z, (u z).length ∂μ

export CoreLaw (carrier_eq dense_localized lives lipschitz_restrict caps_restrict
  tendsto_restrict tendsto_rho)
export CloseLaw (close_dist isClosed_close geoconvex_close wClosed_close)
export LengthLaw (tendsto_length continuousOn_length length_chord length_wCenter
  harmonic_length)
export UniformLengthLaw (length_rate)
export TailLaw (isClosed_tails geoconvex_tails wClosed_tails split_limsup close_tails
  close_tails_zero tails_low_mono tails_high_mono)
export UniformTailLaw (tails_close tail_bounds close_bounds)
export BaryLaw (length_bary length_bary1)

class CoreFacts : Prop where
  coreLaw : CoreLaw
  closeLaw : CloseLaw
  lengthLaw : LengthLaw
  uniformLengthLaw : UniformLengthLaw
  tailLaw : TailLaw
  uniformTailLaw : UniformTailLaw
  baryLaw : BaryLaw

attribute [instance] CoreFacts.coreLaw CoreFacts.closeLaw CoreFacts.lengthLaw
  CoreFacts.uniformLengthLaw CoreFacts.tailLaw CoreFacts.uniformTailLaw CoreFacts.baryLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
