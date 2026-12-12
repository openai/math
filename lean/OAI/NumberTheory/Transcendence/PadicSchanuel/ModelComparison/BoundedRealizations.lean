module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ApproximateComparisons

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable (b : MeasurementData s)

section
variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

/-- Realizable by a hatched reel. -/
def Lit (U : ℝ) (x : LimitState s.batch (fun i => X (s.f.n i))) : Prop :=
  ∃ y, b.RecordsWithin X U x y ∧ b.H.admissiblePair _ (b.still _ y)

variable {U : ℝ} {x : LimitState s.batch (fun i => X (s.f.n i))}

lemma lit_anchor (hn : ∃ C, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ U) :
    Lit b X U (LimitState.anchor s.batch _ t) := by
  have hx := s.f.sized_block X hn
  have hg : b.H.admissiblePair (j.plan.block X) (.ghz _ _ _
      (fun n => j.plan.K n * 0) (fun n => j.plan.K n * t)) := by
    refine b.H.ghz_small hx (.of_forall fun n => (j.plan.warm_block _ n).1)
      _ _ ⟨t, .of_forall fun n => ?_⟩
    have ht' := mul_nonneg (j.plan.K_pos n).le ht
    rw [mul_zero, mul_comm t]
    exact ⟨neg_nonpos.mpr ht', ht', le_rfl⟩
  refine ⟨_, b.recordsWithin_of_disk X (Growth.StateFamily.caps_anchor _ _ ht hu) (Growth.StateFamily.represents_anchor ..),
    b.H.of_eventually (b.H.perm (j.plan.readLabel X) hg) (.of_forall fun i _ _ => ?_)⟩
  rw [MeasurementData.still, MeasurementData.disk, Growth.StateFamily.anchor, (b.T i).record_anchor _ ht]
  rfl

variable {b X}

lemma Lit.relabel (h : Lit b X U x)
    (e : ∀ n, X n ≃ Y n) (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    Lit b Y U (x.relabel (fun i => e (s.f.n i))) := by
  obtain ⟨_, h, hh⟩ := h
  let E : Perm (bandRack X) (bandRack Y) := fun n _ => Equiv.arrowCongr (.refl _) (e n)
  exact ⟨_, h.relabel Y he, b.H.perm E hh⟩

variable {Y}

lemma Lit.pack (h : Lit b X U x)
    {y} (k : Lit b Y U y) :
    Lit b (fun n => X n × Y n) U (x.pack y) := by
  obtain ⟨_, h, hh⟩ := h
  obtain ⟨_, k, hk⟩ := k
  exact ⟨_, h.pack k, b.H.perm (MeasurementData.zip X Y) (b.H.pack hh hk)⟩

end

open MatrixModels

variable {L : ℕ} [Fact L.Prime] [HasSubmoduleCharts] {I : Type} [Fintype I] [DecidableEq I]
variable {U : ℝ}

lemma Seat.lit (P : Seat s L I) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : t + r ≤ U) :
    Lit b (s.wordsBase I) U ((P.read t).shift r) := by
  have qc : s.batch.QuasiAdditiveEquiv (fun i => chart (P.pull i)) :=
    CompatibleRadixScale.qiso_chart ⟨s.weight_tendsto, _, s.width_tendsto⟩ _
  rw [read, reading_eq, ← LimitState.relabel_shift qc, LimitState.shift_pack, LimitState.shift_anchor,
    LimitState.shift_anchor, zero_add]

  obtain ⟨C,hC⟩ := s.bus_bdd I
  have h : ∀ᶠ i in s.f.V,
      s.batch.weight i * (width (cold (P.pull i)) + width (hot (P.pull i))) ≤ C := by
    filter_upwards [hC] with i hi
    rwa [← width_prod, width_congr (chart (P.pull i))]

  refine Lit.relabel _ (Lit.pack
    (lit_anchor b (fun n => cold (P n)) ⟨C,?_⟩ hr ((le_add_of_nonneg_left ht).trans hu))
    (lit_anchor b (fun n => hot (P n)) ⟨C,?_⟩ (add_nonneg ht hr) hu))
    (fun n => chart (P n)) qc
  · exact h.mono fun i hi => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (width_nonneg _)) (s.batch.nonneg i)).trans hi
  · exact h.mono fun i hi => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (width_nonneg _)) (s.batch.nonneg i)).trans hi

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
