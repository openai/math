module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionAfter
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fee
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold

/-!
# Exposing with limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Sun

section
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

def Forms (x : StateSpace A t ι) (f : (n : ℕ) → A (box ι n)) : Prop :=
  Tendsto (fun n => AmbientSpace.embed t (f n)) atTop (𝓝 x.val)

lemma Forms.near [AmbientSpace.AmbientFacts] [CoreFacts] {x : StateSpace A t ι} {f} (h : Forms x f) :
    Tendsto (fun n => dist (f n) (x.rho n)) atTop (𝓝 0) := by
  unfold Forms at h
  simpa only [AmbientSpace.dist_embed, dist_self] using h.dist (tendsto_rho x)

lemma Forms.fold [AmbientSpace.FoldBaseFacts] [FoldFacts] (j : ℕ) {k : ℕ}
    {x : StateSpace A t (StateBlocks k × ι)} {f} (h : Forms x f) :
    Forms (x.fold j k) (fun n => (radial n).fold j k (f n)) := by
  rw [Forms, val_fold]
  exact (((AmbientSpace.wMap_fold j k).continuous.tendsto _).comp h).congr
    fun n => (AmbientSpace.embed_fold (radial n) j k (f n)).symm

variable [WarmFacts]

lemma warm_limit {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    Forms (warm t v) (fun n => warmOn t v (radial n)) := by
  obtain ⟨a,g⟩ := warm_bounds (ι := ι) t.width
  exact tendsto_const_nhds.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((a.ready_eventually _).mono fun _ => (g le_rfl hv).2) a.tendsto_fee)

def cloud {R : ℕ} (t : Therm) (v : A (innerLabels ι R)) (k n : ℕ) : A (box (StateBlocks k × ι) n) :=
  Arena.reynolds t.u (rawPile t v k n)

variable [Arena.Facts] [Arena.ReynoldsFact]

omit [WarmFacts] [A.FlagInterpolation] in
lemma cloud_eq {R : ℕ} (v : A (innerLabels ι R)) (k n : ℕ) :
    cloud t v k n = (radial n).pile (fun _ => warmOn t v (radial n)) :=
  After.stacked_pile _ (radial n) (raw t v n) k

variable [AmbientSpace.AmbientFacts] [TensorFacts]

lemma cloud_limit {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) (k : ℕ) :
    Forms ((warm t v).power (StateBlocks k)) (cloud t v k) := by
  rw [Forms, power, val_pile]
  simp only [cloud_eq]
  refine ((AmbientSpace.continuous_pile.tendsto _).comp
    (tendsto_pi_nhds.mpr fun _ : StateBlocks k => warm_limit hv)).congr fun n => ?_
  erw [AmbientSpace.embed_pile]
  rfl

variable [AmbientSpace.FoldBaseFacts] [FoldFacts]

lemma spread_warm {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) (j n : ℕ) :
    spread j n (warm t v) = power (StateBlocks n) (warm t v) := by
  suffices (power (StateBlocks n) (warm t v)).fold j n = warm t v by
    exact (congrArg (spread j n) this).symm.trans (spread_fold ..)
  refine ext (tendsto_nhds_unique ((cloud_limit hv n).fold j) ?_)
  refine (warm_limit hv).congr' ?_
  filter_upwards [DigitBand.eventually_radial ((Region.dark R).all ι)] with k hk
  rw [cloud_eq]
  exact congrArg (AmbientSpace.embed t) (After.fixed_seed j hv hk n).symm

end

variable [AmbientSpace.AmbientFacts] [CoreFacts] [ActionFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

-- As Motion.Unit.holds with ordinary convergence.
lemma Forms.act {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {p} (hp : BatchCode g p)
    {x : StateSpace A t ι} {f} (h : Forms x f) :
    Forms (x.act g) (fun n => run (p n) (f n)) := by
  refine (implement hg hp x).congr_dist (h.near.congr fun n => ?_)
  rw [AmbientSpace.dist_embed, dist_run, dist_comm]

variable [Arena.Facts] [Arena.ReynoldsFact] [WarmFacts] [TensorFacts]
    [AmbientSpace.FoldBaseFacts] [FoldFacts]

lemma spin_limit {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) {k : ℕ}
    {g : Matrix (StateBlocks k × ι) (StateBlocks k × ι) ℝ} (hg : |g.det| = 1)
    {p} (hp : BatchCode g p) :
    Forms (spin 0 k g (warm t v))
      (fun n => (radial n).fold 0 k (run (p n) (cloud t v k n))) := by
  rw [spin, spread_warm hv]
  exact ((cloud_limit hv k).act hg hp).fold 0

end Sun

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
