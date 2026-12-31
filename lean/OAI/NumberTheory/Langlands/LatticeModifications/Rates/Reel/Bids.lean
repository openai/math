module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Brush

/-!
# Prices from mixed bills

Consumer-facing predicate on a single sample. Caller supplies
a relative bill map `C : R.Temp → ℝ` (depends on site; witness via
columns separately). Applications:
* For a low fee, bid using any multiple of the root slate.
* For visibility, check two secants per slate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

variable {Leg : Type} {c : ClockData Leg} {R : Reel c}
variable {g : R.Groups}

/-- Supporting secants hypothesis for variation in one slate.
(The reading is allowed tolerance `u * cap⁻³`.) -/
def Secants (s u : ℝ) (C : R.Temp → ℝ) (t : R.Temp) (d : R.Slate) : Prop :=
  ∃ a, (cap s)⁻¹ ≤ a ∧ a ≤ 1 ∧
    0 ≤ t + a • d.t ∧ 0 ≤ t - a • d.t ∧
    C t + a * (d.ell - u / cap s ^ 3) ≤ C (t + a • d.t) ∧
    C t - a * (d.ell + u / cap s ^ 3) ≤ C (t - a • d.t)

namespace Plan

/-- Price `l` valid for containment. -/
def Bid (P : R.Plan g) (s u : ℝ) (C : R.Temp → ℝ) (l : ℝ) : Prop :=
  ∃ a, 0 ≤ a ∧ a ≤ cap s ∧
    l + u / cap s ≤ C (a • P.root.t) - a * P.root.ell

/-- Price `h` valid for delivery. -/
structure Lift (P : R.Plan g) (s u : ℝ) (C : R.Temp → ℝ) (h : ℝ) : Prop where
  cost : C P.root.t - P.root.ell + u / cap s ≤ h
  root : Secants s u C P.root.t P.root
  coat (i : g.Color) : Secants s u C P.root.t (P.coat i)

end Plan

lemma monoPlan_lift (B : R.Brush) {d : R.Slate} {s u : ℝ}
    {C : R.Temp → ℝ} {h : ℝ}
    (cost : C d.t - d.ell + u / cap s ≤ h)
    (sec : Secants s u C d.t d) :
    (monoPlan B d).Lift s u C h :=
  ⟨cost, sec, fun i => Empty.elim i⟩

lemma secants_of_exact {s u a : ℝ} (hu : 0 ≤ u)
    {C : R.Temp → ℝ} {t : R.Temp} {d : R.Slate}
    (ha : (cap s)⁻¹ ≤ a) (ha' : a ≤ 1)
    (add : 0 ≤ t + a • d.t) (sub : 0 ≤ t - a • d.t)
    (plus : C (t + a • d.t) = C t + a * d.ell)
    (minus : C (t - a • d.t) = C t - a * d.ell) :
    Secants s u C t d := by
  refine ⟨a, ha, ha', add, sub, ?_, ?_⟩
  · rw [plus]
    have : 0 ≤ a := le_trans (by positivity) ha
    gcongr
    exact sub_le_self _ (by positivity)
  · rw [minus]
    have : 0 ≤ a := le_trans (by positivity) ha
    gcongr
    exact le_add_of_nonneg_right (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel
