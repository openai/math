module

public import OAI.NumberTheory.Langlands.PNT.Sharp
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.PNT.Operations

/-! Linearity and nonvanishing consequences of a PNT. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real Filter Set

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Size ι} {r : Rate} {w : ι → E} {d : E}

lemma HasPrimeLaw.unique (h : HasPrimeLaw r S w d) {d' : E} {r' : Rate}
    (h' : HasPrimeLaw r' S w d') : d = d' :=
  tendsto_nhds_unique h.theta_limit h'.theta_limit

lemma HasPrimeLaw.frequently (h : HasPrimeLaw r S w d) (hd : d ≠ 0) :
    ∃ᶠ i in cofinite, w i ≠ 0 := by
  intro hnot
  apply hd
  refine h.unique ((HasPrimeLaw.zero r S).congr_cofinite ?_)
  exact hnot.mono fun _ hi => not_not.mp hi

lemma HasPrimeLaw.net (h : HasPrimeLaw r S w d) (hd : d ≠ 0)
    {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, ∃ i, S.L i ∈ Ioo (t+a) (t+b) ∧ w i ≠ 0 := by
  have ht := h.total_window a b (fun t => Ioo (t+a) (t+b)) (fun _ => .Ioo (by gcongr))
  have hn : (exp b - exp a) • d ≠ 0 :=
    smul_ne_zero (sub_pos.mpr (exp_lt_exp.mpr hab)).ne' hd
  filter_upwards [ht.eventually_ne hn] with t ht
  by_contra! hnot
  apply ht
  have hz : S.total w (Ioo (t+a) (t+b)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hnot _ ((S.mem_window bddAbove_Ioo).mp hi), smul_zero]
  rw [hz, smul_zero]

lemma HasPrimeLaw.smul_right {w : ι → ℝ} {d : ℝ} (h : HasPrimeLaw r S w d) (x : E) :
    HasPrimeLaw r S (fun i => w i • x) (d • x) :=
  h.map ((ContinuousLinearMap.id ℝ ℝ).smulRight x)

variable {κ : Type} [Fintype κ] {wt : κ → ι → ℝ} {mean C : ℝ}

/-- Linearity over finitely many weights with equal mean. -/
lemma HasPrimeLaw.combine (h : ∀ k, HasPrimeLaw r S (wt k) mean) (f : κ → E)
    (hw : ∀ i, w i = ∑ k, wt k i • f k) :
    HasPrimeLaw r S w (mean • ∑ k, f k) := by
  rw [funext hw, Finset.smul_sum]
  exact HasPrimeLaw.sum (fun k _ => (h k).smul_right (f k))

lemma Sharp.combine (h : ∀ k, Sharp S (wt k) mean C) (f : κ → E)
    (hw : ∀ i, w i = ∑ k, wt k i • f k) :
    Sharp S w (mean • ∑ k, f k) (C * ∑ k, ‖f k‖) := by
  rw [funext hw, Finset.smul_sum, Finset.mul_sum]
  exact Sharp.sum (fun k _ => (h k).smul_right (f k))

end OAI.NumberTheory.Langlands.PNT
