module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketSequences

/-! A sharper K-prefix conclusion allowing lengths tending to infinity in
the ordinary sense. The guard also works for a shelf valid just in the fixed
ultrafilter. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter

variable [Digit] {V : Chapel} {I ι : Type} {a : ι → Hour V I}
    {u : Ultrafilter ι}

open Classical in
/-- Keep as much of the prefix as fits and is within the log-budget. -/
def tally (k : ι → ℝ) (s : Collection a) (i : ι) : ℕ :=
  Nat.findGreatest (fun n => ∀ r < n, (s.row r i).Fits s.fmt (k i)) ⌊Real.log (k i)⌋₊

def Edged {O : Type*} (k : LogScale u) (t : Therm) (α : ℝ)
    (sees : O → EvaluationWindow a → Prop) : Prop :=
  ∀ {κ : Type} [Countable κ] (s : κ → Collection a),
    (∀ c, (s c).Valid ↑u k.height α) →
    ∃ o : O, ∀ c, EvaluationWindow.Aligned k t (s c) (tally k.height (s c)) (sees o)

variable (k : ι → ℝ) (s : Collection a)
lemma tally_le (i) : tally k s i ≤ ⌊Real.log (k i)⌋₊ := by
  classical
  exact Nat.findGreatest_le _

lemma tally_fits (i) : ∀ r < tally k s i, (s.row r i).Fits s.fmt (k i) := by
  classical
  exact Nat.findGreatest_spec
    (P := fun n => ∀ r < n, (s.row r i).Fits s.fmt (k i))
    (Nat.zero_le _) (by simp)

variable {k s}
/-- Use either in the fixed Ultrafilter or as ordinary convergence. -/
lemma tendsto_tally {l : Filter ι} {α}
    (hk : Tendsto k l atTop) (hs : s.Valid l k α) :
    Tendsto (tally k s) l atTop := by
  classical
  refine tendsto_atTop.2 fun n => ?_
  have fit : ∀ᶠ i in l, ∀ r : Fin n, (s.row r.val i).Fits s.fmt (k i) :=
    eventually_all.mpr fun r => hs.fits r.val
  have grows := tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp hk)
  filter_upwards [fit, grows.eventually (eventually_ge_atTop n)] with i hi h
  unfold tally
  exact Nat.le_findGreatest h (fun r hr => hi ⟨r, hr⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
