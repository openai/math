module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.PeakDefs
import OAI.NumberTheory.Langlands.PNT.Rate

/-!
# Peaks of the normalized second moment

For arbitrary fixed finite range of band shifts. As in the R-tuple construction,
take two-sided exponential near-records. We use Chebyshev cumulative moment
of the normalized weight in place of a short-interval mass.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Real Filter Finset
open PNT

/-- Pick an arbitrarily late near-record with controlled future growth. -/
lemma record {b C : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ C) {f : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → f t ≤ C * exp (b * t)) (hu : ∀ D : ℝ, ∃ t ≥ (0 : ℝ), D < f t) :
    ∃ᶠ T in atTop, 1 ≤ f T ∧
      ∀ t : ℝ, 0 ≤ t → f t ≤ 3 / 2 * f T * exp (b * max (t - T) 0) := by
  refine frequently_atTop.mpr fun t₀ => ?_
  let D := C * exp (b * t₀) + 1
  have hd : 1 ≤ D := by unfold D; simp; positivity
  obtain ⟨k, hk, hk'⟩ := hu (2 * D)
  let g (t : ℝ) := f t / exp (b * max (t - k) 0)
  let s := g '' Set.Ici 0
  have hs : BddAbove s := by
    use C * exp (b * k)
    rintro _ ⟨t, ht, rfl⟩
    unfold g
    rw [div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add, ← mul_add]
    refine (hg t ht).trans ?_
    gcongr
    linarith [le_max_left (t - k) 0]
  have hs' : 2 * D < sSup s :=
    hk'.trans_le (le_csSup hs ⟨k, hk, by simp [g]⟩)
  obtain ⟨_, ⟨T, hT, rfl⟩, hT'⟩ := exists_lt_of_lt_csSup
    (show s.Nonempty from ⟨_, k, hk, rfl⟩) (by linarith : 2 / 3 * sSup s < sSup s)
  have hD : D ≤ f T := by
    have h : D ≤ g T := by linarith
    exact (le_mul_of_one_le_right (zero_le_one.trans hd)
      (one_le_exp (by positivity))).trans ((le_div_iff₀ (exp_pos _)).mp h)
  have h1 := hd.trans hD
  refine ⟨T, ?_, h1, fun t ht => ?_⟩
  · by_contra! hlt
    have : D ≤ C * exp (b * t₀) := (hD.trans (hg T hT)).trans (by gcongr)
    unfold D at this
    linarith
  · have h : g t ≤ 3 / 2 * g T := (le_csSup hs ⟨t, ht, rfl⟩).trans (by linarith)
    refine ((div_le_iff₀ (exp_pos _)).mp h).trans ?_
    unfold g
    rw [← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc, ← exp_sub, ← mul_sub]
    gcongr
    grind

variable {w : Nat.Primes → ℝ} {β L t : ℝ}

def moment (w : Nat.Primes → ℝ) (t : ℝ) := primes.theta w (exp t)

def tint (w : Nat.Primes → ℝ) (β : ℝ) (q : Nat.Primes) := w q / exp (β * primes.L q)

lemma tint_nonneg (h : Signal w β) (q) : 0 ≤ tint w β q :=
  div_nonneg (h.nonneg _) (exp_pos _).le

def M (w : Nat.Primes → ℝ) (β t : ℝ) := moment (tint w β) t / exp t

lemma window_le (h : Signal w β) (T) :
    primes.mass w (Set.Icc T (T+1)) * exp (-β*T-|β|-1) ≤ M w β (T+1) := by
  unfold Size.mass M moment Size.theta
  simp only [smul_eq_mul]
  rw [le_div_iff₀ (exp_pos _), mul_assoc, ← exp_add, sum_mul]
  have sub : primes.window (Set.Icc T (T+1)) ⊆ primes.through (exp (T+1)) := by
    intro q hq
    rw [primes.mem_through, ← primes.exp_L, exp_le_exp]
    exact ((primes.mem_window bddAbove_Icc).mp hq).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun q _ _ => mul_nonneg (primes.L_pos q).le (tint_nonneg h q)))
  refine sum_le_sum fun q hq => ?_
  rw [← primes.exp_L, tint, div_mul_eq_mul_div, div_mul_eq_mul_div]
  obtain ⟨hl, hr⟩ := (primes.mem_window bddAbove_Icc).mp hq
  rw [mul_div_assoc, ← exp_sub, div_eq_mul_inv (w q), ← exp_neg, ← mul_assoc]
  gcongr
  · exact mul_nonneg (primes.L_pos q).le (h.nonneg q)
  · nlinarith [le_abs_self β, abs_nonneg β]

lemma Band.sum_bounds (hw : ∀ q, 0 ≤ w q)
    {s : Finset Nat.Primes} (hs : Band L t s) (hL : 0 ≤ L) :
    moment w t - moment w (t - L) ≤ ∑ q ∈ s, primes.L q * w q ∧
      ∑ q ∈ s, primes.L q * w q ≤ moment w (t + L) := by
  classical
  have mem (u : ℝ) (q) : q ∈ primes.through (exp u) ↔ primes.L q ≤ u := by
    rw [primes.mem_through, ← primes.exp_L, exp_le_exp]
  have nn (q) : 0 ≤ primes.L q * w q := mul_nonneg (primes.L_pos q).le (hw q)
  unfold moment Size.theta
  simp only [smul_eq_mul]
  constructor
  · rw [← sum_sdiff_eq_sub (primes.through_mono (exp_le_exp.mpr (sub_le_self t hL)))]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => nn q)
    intro q hq
    rw [Finset.mem_sdiff, mem, mem, not_le] at hq
    exact hs.core _ hq.2 hq.1
  · exact sum_le_sum_of_subset_of_nonneg
      (fun q hq => (mem _ q).mpr (hs.bounds q hq).2) (fun q _ _ => nn q)

variable [SharpPrimeTheorem]

lemma mass_estimates :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → moment (fun _ => 1) t ≤ C * exp t) ∧
    (∀ᶠ t in atTop, |moment (fun _ => 1) t - exp t| ≤ exp t / 8) := by
  obtain ⟨c, hc, C, hC, h⟩ := SharpPrimeTheorem.sharp
  have h' (t) (ht : 0 ≤ t) : |moment (fun _ => 1) t - exp t| ≤
      C * exp t * Rate.sharp.decay c t := by
    simpa [moment] using h _ (one_le_exp ht)
  constructor
  · refine ⟨1 + C * 64, by positivity, fun t ht => ?_⟩
    have : moment (fun _ => 1) t - exp t ≤ C * exp t * 64 :=
      (abs_le.mp (h' t ht)).2.trans
        (mul_le_mul_of_nonneg_left (Rate.bounded _ hc ht) (by positivity))
    linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ), (Rate.tendsto Rate.sharp hc).eventually
        (ge_mem_nhds (by positivity : 0 < 1 / 8 / C))] with t ht ht'
    refine (h' t ht).trans ?_
    have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hC).mp ht') (exp_pos t).le
    linarith

lemma band_denominator (hL : log 2 ≤ L) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ s, Band L t s →
      exp t / 4 ≤ ∑ q ∈ s, primes.L q ∧ (∑ q ∈ s, primes.L q) ≤ 2 * exp (t + L) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨x, hx⟩ := eventually_atTop.1 mass_estimates.2
  refine ⟨max 0 (x + L), le_max_left .., fun t ht s hs => ?_⟩
  have ht' := le_trans (le_max_right _ _) ht
  obtain ⟨lb, ub⟩ := hs.sum_bounds (w := fun _ => 1) (fun _ => zero_le_one) hL0
  simp only [mul_one] at lb ub
  constructor
  · have : exp (t - L) ≤ exp t / 2 := by
      rw [exp_sub]
      gcongr
      exact (log_le_iff_le_exp (by norm_num)).mp hL
    linarith [(abs_le.mp (hx t (by linarith))).1,
      (abs_le.mp (hx (t - L) (by linarith))).2, exp_pos t]
  · linarith [(abs_le.mp (hx (t + L) (by linarith))).2, exp_pos (t + L)]

lemma M_upper (h : Signal w β) {a} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → M w β t ≤ C * exp (a*t) := by
  let v := tint w β
  have hv : ∀ᶠ q in cofinite, v q ≤ exp (a * primes.L q) := by
    filter_upwards [h.upper (a+β) (by linarith)] with q hq
    apply (div_le_iff₀ (exp_pos _)).mpr
    rwa [← exp_add, ← add_mul]
  have fin : {q | ¬ v q ≤ exp (a * primes.L q)}.Finite := hv
  obtain ⟨D, hD⟩ := (fin.image v).bddAbove
  obtain ⟨C, hC, hC'⟩ := mass_estimates.1
  have hD' : 1 ≤ max D 1 := le_max_right _ _
  refine ⟨C * max D 1, by positivity, fun t ht => ?_⟩
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [mul_assoc C, mul_right_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC' t ht) (by positivity))
  unfold moment Size.theta
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [smul_eq_mul, smul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (primes.L_pos q).le
  by_cases b : v q ≤ exp (a * primes.L q)
  · rw [primes.mem_through, ← primes.exp_L, exp_le_exp] at hq
    exact b.trans (le_trans (by gcongr) (le_mul_of_one_le_left (exp_pos _).le hD'))
  · exact ((hD ⟨q, b, rfl⟩).trans (le_max_left ..)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

lemma high (h : Signal w β) (W : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ U in atTop, exp (-ε*U) ≤ M w β U ∧
      ∀ t, 0 ≤ t → |t-U| ≤ W → M w β t ≤ 7 / 4 * M w β U := by
  have mem : ∀ᶠ a in nhds (0:ℝ), a < ε ∧ exp (a * W) < 7 / 6 :=
    (eventually_lt_nhds hε).and ((continuous_exp.continuousAt.comp
      (continuousAt_id.mul continuousAt_const)).eventually
        (eventually_lt_nhds (by simp; norm_num)))
  have ev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, ae, small⟩ := (ev.and
    (mem.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < a at ha
  let f t := M w β t * exp (a*t)
  obtain ⟨C, hC, b⟩ := M_upper h ha
  have up t (ht : 0 ≤ t) : f t ≤ C * exp ((a+a)*t) := by
    rw [add_mul, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b t ht) (exp_pos _).le
  have lo D : ∃ t ≥ (0:ℝ), D < f t := by
    have e : Tendsto (fun T => exp (a/2*T + (a-|β|-1))) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _
        (tendsto_id.const_mul_atTop (by positivity)))
    obtain ⟨T, hT, ht, d⟩ := ((h.lower (β-a/2) (by linarith)).and_eventually
      ((eventually_ge_atTop 0).and (e.eventually (eventually_gt_atTop D)))).exists
    have r := (mul_le_mul_of_nonneg_right hT.le (exp_pos _).le).trans (window_le h T)
    refine ⟨T+1, by linarith, d.trans_le (le_trans ?_
      (mul_le_mul_of_nonneg_right r (exp_pos _).le))⟩
    rw [← exp_add, ← exp_add]
    exact le_of_eq (by ring_nf)

  refine ((record (by positivity) hC up lo).and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro U ⟨⟨top, g⟩, hU⟩
  have pos : exp (-ε*U) ≤ M w β U := by
    refine le_trans ?_ ((div_le_iff₀ (exp_pos _)).mpr top)
    rw [one_div, ← exp_neg, ← neg_mul]
    gcongr
  refine ⟨pos, fun t ht hw => ?_⟩
  refine ((le_div_iff₀ (exp_pos _)).mpr (g t ht)).trans ?_
  unfold f
  rw [← mul_assoc, mul_assoc _ (exp _), mul_div_assoc, ← exp_add, ← exp_sub]
  have mp : 0 ≤ M w β U := (exp_pos _).le.trans pos
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ small.le) (by positivity))
    (le_of_eq (by ring))
  rw [exp_le_exp]
  rcases abs_le.mp hw with ⟨x,y⟩
  rcases le_total t U with z|z
  · rw [max_eq_right (sub_nonpos.mpr z)]
    nlinarith
  · rw [max_eq_left (sub_nonneg.mpr z)]
    nlinarith

omit [SharpPrimeTheorem] in
lemma avg_mono {u v : Nat.Primes → ℝ} {A B : ℝ} {s : Finset Nat.Primes}
    (h : ∀ q ∈ s, A * u q ≤ B * v q) :
    A * avg u s ≤ B * avg v s := by
  simp only [avg, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun q hq => ?_)
    (sum_nonneg (fun q _ => (primes.L_pos q).le))
  rw [mul_left_comm, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h q hq) (primes.L_pos q).le

omit [SharpPrimeTheorem] in
lemma compare (h : Signal w β) (hL : 0 ≤ L) {s} (hs : Band L t s) :
    avg w s ∈ Set.Icc
      (exp (β*t) * (exp (|β| * (2*L)))⁻¹ * avg (tint w β) s)
      (exp (β*t) * exp (|β| * (2*L)) * avg (tint w β) s) := by
  have b q (hq : q ∈ s) : |β * (primes.L q - t)| ≤ |β| * (2*L) := by
    rw [abs_mul]
    gcongr
    obtain ⟨lo,hi⟩ := hs.bounds _ hq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e q : 1 * w q = exp (β * primes.L q) * tint w β q := by
    rw [tint, mul_div_cancel₀ _ (exp_pos _).ne', one_mul]
  rw [← one_mul (avg w s), ← exp_neg, ← exp_add, ← exp_add]
  constructor <;>
    refine avg_mono fun q hq => ?_ <;>
    rw [e] <;>
    apply mul_le_mul_of_nonneg_right _ (tint_nonneg h q) <;>
    rw [exp_le_exp] <;> linarith [(abs_le.mp (b q hq)).1, (abs_le.mp (b q hq)).2]

lemma stable (h : Signal w β) (hL : log 2 ≤ L) :
    ∃ B > 0, ∀ W : ℝ, 0 ≤ W → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ U in atTop, ∃ m ≥ exp (-ε*U),
        (∀ t, |t-U| ≤ W → ∀ s, Band L t s → avg (tint w β) s ≤ B*m) ∧
        (∀ s, Band L U s → B⁻¹*m ≤ avg (tint w β) s) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨t₀, h0, den⟩ := band_denominator hL
  refine ⟨16 * exp L, by positivity, fun W hW ε hε => ?_⟩
  refine ((high h (W + L) hε).and_eventually (eventually_ge_atTop (t₀+W+L))).mono ?_
  rintro U ⟨⟨hm, g⟩, hU⟩
  let m := M w β U
  have p : 0 < m := (exp_pos _).trans_le hm
  have bound t (ht : |t-U| ≤ W+L) :
      moment (tint w β) t ≤ 7/4 * m * exp t :=
    (div_le_iff₀ (exp_pos _)).mp (g t (by linarith [(abs_le.mp ht).1]) ht)
  refine ⟨m, hm, fun t ht s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨x,y⟩ := abs_le.mp ht
    have lo := (den t (by linarith) s hs).1
    apply (div_le_iff₀ ((by positivity : 0 < exp t / 4).trans_le lo)).mpr
    refine (hs.sum_bounds (tint_nonneg h) hL0).2.trans
      ((bound _ (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [exp_add]
    linarith only [show 0 ≤ m * exp t * exp L by positivity]
  · obtain ⟨lo,hi⟩ := den U (by linarith) s hs
    apply (le_div_iff₀ ((by positivity : 0 < exp U / 4).trans_le lo)).mpr
    refine le_trans (mul_le_mul_of_nonneg_left hi (by positivity)) ?_
    refine le_trans ?_ (hs.sum_bounds (tint_nonneg h) hL0).1
    have a : exp (U-L) ≤ exp U / 2 := by
      rw [exp_sub]
      gcongr
      exact (log_le_iff_le_exp (by norm_num)).mp hL
    have b := (bound (U-L) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
      (mul_le_mul_of_nonneg_left a (by positivity))
    have e : moment (tint w β) U = m * exp U := (div_mul_cancel₀ _ (exp_pos _).ne').symm
    rw [exp_add, e]
    calc
      _ = m * exp U / 8 := by field_simp; ring
      _ ≤ _ := by linarith

public theorem Signal.frequent_peak (h : Signal w β) (hL : log 2 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A > 0, ∀ (d : ℕ) (c : Fin (d+1)),
      ∃ᶠ T in atTop, ∃ z, Peak w β L ε A T z c := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨B, hB, g⟩ := stable h hL
  refine ⟨exp (|β| * (2*L)) * B, by positivity, fun d c => frequently_atTop.mpr fun t₀ => ?_⟩
  obtain ⟨U, ⟨m, pm, up, lo⟩, adj, late⟩ :=
    ((g (L*d) (by positivity) (ε/2) (by positivity)).and_eventually
      ((eventually_ge_atTop (2*(L*c))).and (eventually_ge_atTop (t₀ + L*c)))).exists
  let T := U - L*c
  let z := exp (-β*T) / m
  have e : timeAt L T c = U := sub_add_cancel _ _
  have p : 0 < m := (exp_pos _).trans_le pm
  have hz : 0 < z := by unfold z; positivity
  have eq j : z * (exp (β * timeAt L T j) * m) = exp (β * L)^j := by
    rw [← exp_nat_mul]
    unfold z timeAt
    rw [mul_comm _ m, ← mul_assoc, div_mul_cancel₀ _ p.ne', ← exp_add]
    ring_nf
  have r (j : Fin (d+1)) : L*j ≤ L*d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ j.isLt) hL0
  refine ⟨T, le_sub_iff_add_le.mpr late, z, hz, ?_, fun j s hs => ?_, fun s hs => ?_⟩
  · unfold z
    refine (div_le_iff₀ p).mpr (le_trans ?_ (mul_le_mul_of_nonneg_left pm (exp_pos _).le))
    rw [← exp_add, exp_le_exp]
    have hh : U ≤ 2*T := by unfold T; linarith
    linarith only [mul_le_mul_of_nonneg_left hh hε.le]
  · have close : |timeAt L T j - U| ≤ L*d := by
      unfold timeAt T
      rw [abs_le]
      exact ⟨by linarith [r c, show 0 ≤ L*j by positivity],
        by linarith [r j, show 0 ≤ L*c by positivity]⟩
    have b := (compare h hL0 hs).2.trans
      (mul_le_mul_of_nonneg_left (up _ close _ hs) (by positivity))
    rw [← eq]
    exact (mul_le_mul_of_nonneg_left b hz.le).trans_eq (by ring)
  · have b := (mul_le_mul_of_nonneg_left
      (lo _ (e ▸ hs)) (by positivity)).trans (compare h hL0 hs).1
    rw [← eq, mul_inv]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b hz.le)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
