module

public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Interlude

/-!
# Scale the duo comparison at shifted thresholds

Local version (cf. Duet): work under one price ceiling,
allow input estimates at slightly lower thresholds.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open MeasureTheory

variable (f g : Melody) {a b d x y : ℝ}

lemma tune_change (a b : ℝ) :
    f.tune b - f.tune a = ∫ t in a..b, f.pitch t :=
  intervalIntegral.integral_interval_sub_left f.mono.intervalIntegrable f.mono.intervalIntegrable

lemma tune_cost (h : a ≤ b) :
    f.tune b - f.tune a ≤ (b-a)*f.pitch b := by
  rw [tune_change]
  simpa using intervalIntegral.integral_mono_on (μ := volume) h
    f.mono.intervalIntegrable (intervalIntegrable_const (c := f.pitch b))
    (fun _ ht => f.mono ht.2)

lemma tune_gain (h : a ≤ b) :
    (b-a)*f.pitch a ≤ f.tune b - f.tune a := by
  rw [tune_change]
  simpa using intervalIntegral.integral_mono_on (μ := volume) h
    (intervalIntegrable_const (c := f.pitch a)) f.mono.intervalIntegrable
    (fun _ ht => f.mono ht.1)

variable {f g F G : Melody}

private lemma shift (h : a ≤ b)
    (p : ∀ t ≤ b, f.pitch (t-d) ≤ F.pitch t) :
    f.tune (b-d) - f.tune (a-d) ≤ F.tune b - F.tune a := by
  rw [tune_change, tune_change, ← intervalIntegral.integral_comp_sub_right]
  exact intervalIntegral.integral_mono_on h
    (Monotone.intervalIntegrable (fun _ _ h => f.mono (sub_le_sub_right h _)))
    F.mono.intervalIntegrable (fun _ ht => p _ ht.2)

private lemma solo (g : Melody) (h : a ≤ b) (hd : 0 ≤ d)
    (p : ∀ t ≤ b, f.pitch (t-d) ≤ F.pitch t) :
    f.duo g (b-d) - f.duo g (a-d) ≤ F.duo g b - F.duo g a := by
  have hb := le_max_right b (0 : ℝ)
  have hh := le_max_left b 0
  have cb := h.trans hh
  have hh' := (sub_le_self b hd).trans hh
  have cb' := (sub_le_self a hd).trans cb
  rw [f.delay_formula g hb hh', f.delay_formula g hb cb',
    F.delay_formula g hb hh,F.delay_formula g hb cb,
    ← integral_sub (f.delay_integrable g hb hh') (f.delay_integrable g hb cb'),
    ← integral_sub (F.delay_integrable g hb hh) (F.delay_integrable g hb cb)]
  refine integral_mono_ae ((f.delay_integrable g hb hh').sub (f.delay_integrable g hb cb'))
    ((F.delay_integrable g hb hh).sub (F.delay_integrable g hb cb))
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_))
  dsimp
  rw [sub_right_comm b d, sub_right_comm a d]
  exact shift (sub_le_sub_right h _) (fun t ht =>
    p t (ht.trans (sub_le_self b (Melody.delay_nonneg hb hy.1.le))))

lemma sweep (h : a ≤ b) (hd : 0 ≤ d)
    (p : ∀ t ≤ b, f.pitch (t-d) ≤ F.pitch t)
    (q : ∀ t ≤ b, g.pitch (t-d) ≤ G.pitch t) :
    f.duo g (b-d-d) - f.duo g (a-d-d) ≤ F.duo G b - F.duo G a := by
  refine (solo g (sub_le_sub_right h d) hd
    (fun t ht => p t (ht.trans (sub_le_self b hd)))).trans ?_
  simp only [F.duo_comm]
  exact solo F h hd q

private lemma single_eq (g : Melody) (ha : 0 ≤ a)
    (p : ∀ t, 0 ≤ t → t ≤ a → f.tune t = F.tune t) :
    f.duo g a = F.duo g a := by
  have e : ∀ t, t ≤ a → |f.tune t - F.tune t| ≤ 0 := by
    intro t ht
    rcases le_total 0 t with s|s
    · simp [p t s ht]
    · simp [f.tune_nonpos s,F.tune_nonpos s]
  simpa [sub_eq_zero] using Melody.duo_bound_abs g ha le_rfl e

lemma duo_eq (ha : 0 ≤ a)
    (p : ∀ t, 0 ≤ t → t ≤ a → f.tune t = F.tune t)
    (q : ∀ t, 0 ≤ t → t ≤ a → g.tune t = G.tune t) :
    f.duo g a = F.duo G a := by
  rw [single_eq g ha p,F.duo_comm,F.duo_comm,single_eq F ha q]

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
