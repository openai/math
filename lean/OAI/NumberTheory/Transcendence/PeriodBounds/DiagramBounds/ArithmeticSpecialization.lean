module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.GridChoices
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.GrowingPrefixes

/-! Arithmetic specialization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open DiagramBounds VolumeComparison PriceSelection LimitStates Filter OAI.NumberTheory.Transcendence.Schanuel MovingFlags

variable {I ι : Type} {U : Ultrafilter ℕ}

abbrev GateScaleOf {x : ℝ} (w : Wick x U) (big : 2 ≤ x) (oil : ∀ b, ThermalPrice.Thermal (VolumeComparison.tick b)) :
    GateScale x where
  pod := ⟨JointSampling.dayBurn U w.free, fun _ => .east, oil⟩
  free := w.free
  step := rfl
  tick := rfl
  large := big
  J := w.J
  bottom := w.u
  depth := w.M
  colder := w.tendsto

variable [Digit] [OriginalSpaceLaws] {V : Chapel} {u : Ultrafilter ι}
    {k : LogScale u} {a : ι → Hour V I}

abbrev Ministry (a : ι → Hour V I) (U : Ultrafilter ℕ) :=
  ∀ i, PacketChoices (a i).leaf U

/-- Thermal choices downstream of the arithmetic picks.
Any packet sequence, Wick (bottom choices) sequence and policy.
We even allow changing extensions to ℂ as long as the embedding on
the enlarged number field agrees. -/
structure Survey (k : LogScale u) (m : Ministry a U) where
  packet : ι → I
  wick (i : ι) : Wick (k.height i) U
  policy (i : ι) : ((m i).fuel (wick i) (packet i)).Policy
  pick (i : ι) : (a i).Choice (packet i)
  agree (i : ι) : (m i).d.sel (pick i) = (m i).σ (packet i)

abbrev Survey.standard (m : Ministry a U) (packet : ι → I)
    (wick : ∀ i, Wick (k.height i) U)
    (policy : ∀ i, ((m i).fuel (wick i) (packet i)).Policy) :
    Survey k m :=
  ⟨packet, wick, policy, fun i => (m i).pick (packet i), fun _ => rfl⟩

namespace Survey
variable {m : Ministry a U} (s : Survey k m) (big : ∀ i, 2 ≤ k.height i)

@[implicit_reducible] def hearth : ExactCosts k where
  candle i := GateScaleOf (s.wick i) (big i) ((m i).book.oil ((m i).σ (s.packet i)))
  policy := s.policy
  matchedTemperature i := (m i).book.fuel_melted (s.wick i) _
  flagTemplateLaws i := ⟨(m i).book.fuel_league (s.wick i) _⟩

variable [Arena.Facts]

def ear {t : Therm} (W : Square (s.hearth big).B t) : PacketGrid k a t :=
  ⟨s.hearth big, W, s.packet, s.pick⟩

lemma admissible {t : Therm} (E : ArchCharts V) {N : ℕ} (pos : 1 ≤ N) (plays : ∀ j, (E j).Plays N)
    (W : Square (s.hearth big).B t) (gridBounds : GridBounds k N W) :
    (s.ear big W).Admissible E :=
  ⟨fun _ _ => rfl, N, pos, gridBounds, plays⟩
end Survey

def seesEar [Arena.Facts] (big : ∀ i, 2 ≤ k.height i)
    (t : Therm) (E : ArchCharts V) (m : Ministry a U) (v : EvaluationWindow a) : Prop :=
  ∃ (s : Survey k m) (W : Square (s.hearth big).B t),
    (s.ear big W).Admissible E ∧ v = (s.ear big W).vista E

/-- Arithmetic specialization.
A stronger length guarantee (explicit log threshold) and the
variant with a common growing prefix for all lists. -/
def Specialization : Prop :=
  ∀ [OriginalSpaceLaws] [Arena.Facts] [Digit],
    (Digit.val = 2 ∨ Digit.val = 5) →
    ∀ {V : Chapel} [T2Space V.T] {I ι : Type} [Finite I] {u : Ultrafilter ι}
     (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
    ∀ (t : Therm), 0 < t.width →
    ∀ (k : LogScale u) (a : ι → Hour V I) (E : ArchCharts V) (N : ℕ) (α : ℝ)
      (h : KEnv k a E N α),
      let sees : Ministry a U → EvaluationWindow a → Prop := seesEar h.big t E
      Edged k t α sees ∧ Framed k t α sees

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
