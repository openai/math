module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# Repadding colors, to span target directions

When **configuring hardware**, one can reserve controls for
testing contact at arbitrary native velocities (given strictness margin),
even using hub workers whose actual reader clocks are already
prescribed. Here we give the color bookkeeping to force `Spans`.

Only dummy coordinates change (in the basic colors), continuously.
Chambers, fold compatibility, jump width relations etc. preserved.
We don't assert compatibility of proofs at a fixed hardware after changing
dummies: worker *variants* actually depend on them.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

open Real

variable {Leg : Type} (c : ClockData Leg)

/-- Collapse jumps before panel onset onto that onset. -/
def ontoStart (j : c.Jump) : c.Jump :=
  ⟨j.1, max (c.onsetIdx j.1) j.2⟩

lemma ontoStart_idem (j) : c.ontoStart (c.ontoStart j) = c.ontoStart j := by
  exact congrArg (Sigma.mk j.1) (max_eq_right (le_max_left _ _))

/-- Narrowing linear map on lengths. -/
def narrow (s : ℝ) : (c.Jump → ℝ) →ₗ[ℝ] (c.Jump → ℝ) :=
  s • LinearMap.id + (1 - s) • LinearMap.pi (fun j => LinearMap.proj (c.ontoStart j))

lemma narrow_apply (s x j) :
    c.narrow s x j = s * x j + (1 - s) * x (c.ontoStart j) :=
  rfl

lemma narrow_narrow (s t x) : c.narrow s (c.narrow t x) = c.narrow (s * t) x := by
  funext j
  simp only [narrow_apply, ontoStart_idem]
  ring

lemma narrow_one (x) : c.narrow 1 x = x := by
  funext j
  rw [narrow_apply, sub_self, zero_mul, one_mul, add_zero]

lemma narrow_bijective {s} (hs : s ≠ 0) : Function.Bijective (c.narrow s) :=
  ⟨Function.LeftInverse.injective (g := c.narrow s⁻¹)
      (fun _ => by rw [narrow_narrow, inv_mul_cancel₀ hs, narrow_one]),
   fun x => ⟨c.narrow s⁻¹ x, by rw [narrow_narrow, mul_inv_cancel₀ hs, narrow_one]⟩⟩

lemma narrow_after {j : c.Jump} (h : c.onsetIdx j.1 ≤ j.2) (s x) :
    c.narrow s x j = x j := by
  rw [narrow_apply, show c.ontoStart j = j by simp only [ontoStart, max_eq_right h]]
  ring

lemma span_narrow (h : ∀ i, c.onsetLeg i ≤ (c.onsetLeg i).rev) (s x) :
    c.span (c.narrow s x) = c.span x := by
  funext i
  cases i with
  | inl i => rw [span_inl, span_inl, narrow_after _ le_rfl, narrow_after]; exact h i
  | inr i => rw [span_inr, span_inr, narrow_after _ (Nat.zero_le _), narrow_after _ le_rfl]

lemma panel_span_narrow (a : PanelData) (n : ℕ) (s x) :
    (a.clock n Leg).span ((a.clock n Leg).narrow s x) = (a.clock n Leg).span x := by
  refine span_narrow _ (fun i => ?_) ..
  change (1 : Fin 5) ≤ 3
  decide

/-- Contract the pre-onset dummies in length coordinates.
Use with `0 < s < 1`. -/
def repad (s : ℝ) (t : c.Color) : c.Color :=
  fun j => log (c.narrow s (c.len t) j)

lemma repad_after {j : c.Jump} (h : c.onsetIdx j.1 ≤ j.2) (s t) :
    c.repad s t j = t j := by
  rw [repad, narrow_after _ h, len, log_exp]

lemma speed_repad (s t) : c.speed (c.repad s t) = c.speed t := by
  funext i
  simp only [speed, len, repad_after c (j := c.onset i) le_rfl]

variable {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
include hs

private lemma pos_narrow_len (t j) : 0 < c.narrow s (c.len t) j :=
  add_pos (mul_pos hs.1 (c.len_pos ..))
    (mul_pos (sub_pos.mpr hs.2) (c.len_pos ..))

lemma len_repad (t) : c.len (c.repad s t) = c.narrow s (c.len t) :=
  funext fun j => exp_log (c.pos_narrow_len hs t j)

lemma continuous_repad : Continuous (c.repad s) :=
  continuous_pi fun j =>
    (Continuous.add (continuous_const.mul (continuous_apply j).rexp)
      (continuous_const.mul (continuous_apply (c.ontoStart j)).rexp)).log
        (fun t => (c.pos_narrow_len hs t j).ne')

lemma polar_repad {C : Type*} [Fintype C] (ts : C → c.Color) (x) :
    c.polar (c.repad s ∘ ts) x = c.narrow s (c.polar ts x) := by
  have h (cs : C → c.Color) : c.polar cs x = ∑ i, x i • c.len (cs i) :=
    funext fun j => by rw [Finset.sum_apply]; rfl
  rw [h, h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, len_repad _ hs, map_smul]

lemma repad_shift (r t) :
    c.repad s (c.shift r t) = c.shift r (c.repad s t) := by
  funext j
  apply exp_injective
  change c.len _ j = c.len _ j
  rw [len_repad _ hs, narrow_apply, len_shift, len_shift, len_shift, len_repad _ hs, narrow_apply]
  unfold ontoStart
  ring

lemma repad_fold (p f t) :
    c.repad s (c.fold p f t) = c.fold p f (c.repad s t) :=
  c.repad_shift hs _ _

variable {c} {t : c.Color}

lemma RatLen.repad (h : c.RatLen t) (rat : ∃ r : ℚ, (r : ℝ) = s) :
    c.RatLen (c.repad s t) := by
  obtain ⟨r, rfl⟩ := rat
  intro j
  obtain ⟨a, ha⟩ := h j
  obtain ⟨b, hb⟩ := h (c.ontoStart j)
  refine ⟨r * a + (1 - r) * b, ?_⟩
  rw [len_repad _ hs, narrow_apply]
  push_cast
  rw [ha, hb]

lemma repad_cmp {t' : c.Color} {j k : c.Jump} (h : t j < t' k)
    (h' : t (c.ontoStart j) ≤ t' (c.ontoStart k)) :
    c.repad s t j < c.repad s t' k :=
  (log_lt_log_iff (c.pos_narrow_len hs t j) (c.pos_narrow_len hs t' k)).mpr
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (exp_lt_exp.mpr h) hs.1)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h') (sub_nonneg.mpr hs.2.le)))

lemma repad_diff {j k : c.Jump} {b : ℝ} (h : t j - t k < b)
    (h' : t (c.ontoStart j) - t (c.ontoStart k) < b) :
    c.repad s t j - c.repad s t k < b := by
  rw [sub_lt_iff_lt_add, ← exp_lt_exp, exp_add] at h h' ⊢
  change c.len _ _ < _ * c.len _ _
  rw [len_repad _ hs, narrow_apply, narrow_apply, mul_add, mul_left_comm (exp _) s,
    mul_left_comm (exp _) (1 - s)]
  exact add_lt_add (mul_lt_mul_of_pos_left h hs.1)
    (mul_lt_mul_of_pos_left h' (sub_pos.mpr hs.2))

lemma Basic.repad (h : c.Basic t) : c.Basic (c.repad s t) where
  mono i := by
    intro j k e
    apply repad_cmp hs (h.mono i e)
    exact (h.mono i).monotone (max_le_max_left _ e.le)
  aux i := by
    rw [time, time, repad_after _ (Nat.zero_le _), repad_after _ (Nat.zero_le _)]
    exact h.aux i
  band_lt i j k := by
    apply repad_diff hs (h.band_lt i j k)
    exact h.band_lt i _ _

lemma Before.repad {i i' : Leg} (h : c.Before t i i') :
    c.Before (c.repad s t) i i' := by
  intro j k
  apply repad_cmp hs (h j k)
  exact (h _ _).le

lemma Strict.repad {l} (h : c.Strict l t) : c.Strict l (c.repad s t) :=
  ⟨h.basic.repad hs, h.pairwise.imp (fun e => e.repad hs)⟩

lemma Spread.repad {b} (h : c.Spread b t) : c.Spread b (c.repad s t) := by
  intro i j i' k
  apply repad_diff hs (h i j i' k)
  exact h i _ i' _

lemma Chamber.repad {p f} (h : c.Chamber p f t) : c.Chamber p f (c.repad s t) where
  strict := by rw [← repad_fold _ hs]; exact h.strict.repad hs
  spread := by rw [← repad_fold _ hs]; exact h.spread.repad hs

private lemma lower_repad (i : Leg) :
    c.repad s t (c.onset (.inl i)) - c.lower (c.repad s t) (c.onset (.inl i))
      < -log (1 - s) := by
  let j := c.onset (.inl i)
  obtain ⟨k, e, onto⟩ : ∃ k, c.lower (c.repad s t) j = c.repad s t k ∧ c.ontoStart k = j := by
    unfold lower
    split
    · refine ⟨_, rfl, ?_⟩
      exact congrArg (Sigma.mk j.1) (max_eq_left (by exact Nat.sub_le _ _))
    · exact ⟨j, rfl, congrArg (Sigma.mk j.1) (max_self _)⟩
  change c.repad s t j - _ < _
  rw [e, repad_after c (j := j) le_rfl, sub_lt_iff_lt_add, ← sub_eq_neg_add,
    lt_sub_iff_add_lt, add_comm, ← exp_lt_exp, exp_add, exp_log (sub_pos.mpr hs.2)]
  change _ * c.len t j < c.len (c.repad s t) k
  rw [len_repad _ hs, narrow_apply, onto]
  exact lt_add_of_pos_left _ (mul_pos hs.1 (c.len_pos ..))

lemma reach_repad {w} (i : Leg) (pos : 0 < w (.inl i)) :
    c.reach (c.repad s t) w (.inl i) < w (.inl i) / (1 - s) := by
  have h : c.extraTime (c.repad s t) (.inl i) true -
      c.extraTime (c.repad s t) (.inl i) false < -log (1 - s) := by
    have := log_neg (sub_pos.mpr hs.2) (sub_lt_self 1 hs.1)
    have lo := lower_repad (t := t) hs i
    simp only [extraTime, Bool.false_eq_true, ↓reduceIte]
    linarith [c.extraGap_lower (c.repad s t) (c.onset (.inl i))]
  rw [← exp_lt_exp, exp_neg, exp_log (sub_pos.mpr hs.2)] at h
  rw [div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left h pos

/-- One repadding `s` works for **all** velocities with the indicated ratio margins.
On leg `i` we need velocity at most `(1-s)` times that of any earlier leg
and at most `(1-s) * p` times that of any leg. -/
lemma Native.spans_repad {p l w} (h : c.Native p l w)
    (prev : l.Pairwise fun i i' => w (.inl i') ≤ (1 - s) * w (.inl i))
    (ratio : ∀ i i', w (.inl i') ≤ (1 - s) * (p * w (.inl i))) (t) :
    c.Spans p l (c.repad s t) w where
  native := h
  pairwise := prev.imp fun e => (reach_repad hs _ (h.pos _)).trans_le
    ((div_le_iff₀' (sub_pos.mpr hs.2)).mpr e)
  ratio i i' := (reach_repad hs _ (h.pos _)).trans_le
    ((div_le_iff₀' (sub_pos.mpr hs.2)).mpr (ratio i i'))

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
