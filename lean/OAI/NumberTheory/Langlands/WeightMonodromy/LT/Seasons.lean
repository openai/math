module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Timing
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Windows

/-!
# Sources of seasons
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open _root_.Filter Real

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K} {f : FinPlace F → K}

/-- A polynomial budget at samples. -/
@[expose] def PolySeason (c : Codec E K) (f : FinPlace F → K) (U : Set (FinPlace F)) : Prop :=
  ∃ p : ℕ, ∀ᶠ v in degreeOne F, v ∈ U →
    Cheap c (f v) (log v.q ^ p) (log v.q ^ p)

private theorem of_poly {U} (h : PolySeason c f U)
    (fill : ∀ A, 1 ≤ A → ∀ ε, 0 < ε →
      ∀ᶠ z : ℝ in atTop, ∃ y, z ≤ y ∧ y ≤ z ^ 2 ∧ missingMass U y A ≤ ε) :
    Startup c f := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨b, hb⟩ := cofinite_cut (eventually_degreeOne_iff.mp hp)
  intro ε hε A hA B
  have log9 : Tendsto (fun t => log t ^ 9) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_log_atTop
  filter_upwards [log9.eventually (fill A hA ε hε), tendsto_log_atTop.eventually
    (eventually_ge_atTop B), log9.eventually (eventually_ge_atTop (A + max 0 b)),
    slow_log (18*p) (2^p) hε, slow_log 18 1 hε]
    with t win bt lt hs hs₁
  obtain ⟨y, yl, yu, ym⟩ := win
  change B ≤ log t at bt
  change A + max 0 b ≤ log t ^ 9 at lt
  change y ≤ (log t ^ 9)^2 at yu
  rw [← pow_mul] at yu
  rw [one_mul] at hs₁
  refine ⟨y, le_trans ?_ yl, yu.trans hs₁, U, ym, ?_⟩
  · change _ ≤ log t ^ 9
    linear_combination (log t ^ 8) * bt
  intro v hv hd hx
  obtain ⟨xl, xu⟩ := abs_le.mp hx
  have lo : max 0 b ≤ log v.q := by linarith
  obtain ⟨xp, bx⟩ := max_le_iff.mp lo
  rw [pow_mul, ← mul_pow] at hs
  have cost : log v.q ^ p ≤ ε*t := by
    refine (pow_le_pow_left₀ xp ?_ p).trans hs
    change y ≤ log t ^ 18 at yu
    linarith [le_max_left 0 b]
  exact (hb v bx hd hv).mono cost cost

theorem Startup.all (h : PolySeason c f Set.univ) : Startup c f := by
  refine of_poly h (fun A _ ε hε => ?_)
  filter_upwards [eventually_ge_atTop 1] with z hz
  refine ⟨z, le_rfl, by nlinarith, ?_⟩
  unfold missingMass
  simpa [PNT.Size.mass] using hε.le

theorem Startup.sample {U u} (s : SampleSet U u)
    (gap : ∀ᶠ j in atTop, u (j+1) ≤ u j ^ 2) (h : PolySeason c f U) :
    Startup c f := by
  refine of_poly h (fun A hA ε hε => ?_)
  have aim := (s.missing A (by positivity)).eventually (ge_mem_nhds hε)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (gap.and (aim.and
    (s.tendsto.eventually (eventually_ge_atTop 0))))
  filter_upwards [eventually_gt_atTop (u n)] with z hz
  by_contra! fail
  have low j (hj : n ≤ j) : u j < z := by
    induction j, hj using Nat.le_induction with
    | base => exact hz
    | succ j hj ih =>
      by_contra! high
      obtain ⟨jump, _, pos⟩ := hn j hj
      have toll := fail _ high (jump.trans (pow_le_pow_left₀ pos ih.le _))
      exact toll.not_ge (hn (j+1) (by omega)).2.1
  obtain ⟨j, hj, high⟩ := ((eventually_ge_atTop n).and
    (s.tendsto.eventually (eventually_ge_atTop z))).exists
  exact (low j hj).not_ge high

theorem Returns.poly {δ} (p : ℕ)
    (h : Windows δ (fun ε v => Cheap c (f v) (ε * log v.q) (log v.q ^ p))) :
    Returns c f δ ∅ := by
  refine ⟨p+1, 0, by omega, le_rfl, by simp, ?_⟩
  intro ε hε A
  obtain ⟨t, w, U, wa, wt, cost, good⟩ := h (ε/2) (by positivity) (max A (2^p))
  obtain ⟨wa', wp⟩ := max_le_iff.mp wa
  have tp : 2^p ≤ t := by linarith [show (0:ℝ) ≤ 2^p by positivity]
  have : 0 ≤ t := le_trans (by positivity) tp
  refine ⟨t, w, t^(p+1), wa', wt, by positivity, le_rfl, by simp, U, cost, ?_⟩
  intro v hv hd hq
  obtain ⟨lo, hi⟩ := abs_le.mp hq
  refine (good v hv hd hq).mono ?_ ?_
  · have bound : log v.q ≤ 2*t := by linarith
    linear_combination (ε/2) * bound
  · refine (pow_le_pow_left₀ (by linarith) (show log v.q ≤ 2*t by linarith) _).trans ?_
    rw [mul_pow, pow_succ']
    gcongr

@[expose]
def RateSeason (c : Codec E K) (f : FinPlace F → K) (U : Set (FinPlace F)) (β : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ v in degreeOne F, v ∈ U →
    Cheap c (f v) (ε * log v.q) ((β+ε)* log v.q)

variable {U : Set (FinPlace F)} {β : ℝ}

lemma tendsto_log_q_degreeOne :
    Tendsto (fun v => log v.q) (degreeOne F) atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (FinPlace.tendsto_q_cofinite.mono_left degreeOne_le_cofinite))

theorem RateSeason.poly (h : RateSeason c f U β) : PolySeason c f U := by
  refine ⟨2, ?_⟩
  filter_upwards [h 1 zero_lt_one, tendsto_log_q_degreeOne.eventually
    (eventually_ge_atTop (max 1 (β+1)))] with v good high hv
  change max _ _ ≤ log v.q at high
  obtain ⟨h1, hb⟩ := max_le_iff.mp high
  exact (good hv).mono (by rw [sq];gcongr) (by rw [sq];gcongr)

theorem RateSeason.returns (h : RateSeason c f U β) (hp : 0 ≤ β)
    {u} (s : SampleSet U u) {δ} (hδ : 0 < δ) : Returns c f δ {β} := by
  refine ⟨2, β, by omega, hp, by simp, ?_⟩
  intro ε hε A
  obtain ⟨b, hb⟩ := cofinite_cut (eventually_degreeOne_iff.mp (h (ε/2) (by positivity)))
  let w := max A 1
  have wp : 0 < w := zero_lt_one.trans_le (le_max_right ..)
  have far : ∀ᶠ t : ℝ in atTop, 3*w ≤ t ∧ b+w ≤ t ∧
      2*(β + ε/2) ≤ t ∧ (2*β+ε/2)*w ≤ (ε/2)*t := by
    simp_rw [← div_le_iff₀' (show 0 < ε/2 by positivity)]
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨j, times, cost⟩ := ((s.tendsto.eventually far).and ((s.missing w wp).eventually
    (ge_mem_nhds (show 0 < δ*(2*w) by positivity)))).exists
  generalize u j = t at *
  obtain ⟨wt, bt, kt, small⟩ := times
  have : 0 < t := by linarith
  refine ⟨t, w, (β+ε/2)*(t+w), le_max_left .., wt, by positivity, ?_, ?_, U, cost, ?_⟩
  · have rng : t+w ≤ 2*t := by linarith
    linear_combination (β+ε/2)*rng + t*kt
  · intro s hs x hx
    change s = β at hs
    subst s
    linear_combination small + β*(abs_le.mp hx).1
  intro v hv hd hx
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  refine (hb v (by linarith) hd hv).mono ?_ ?_
  · have bound : log v.q ≤ 2*t := by linarith
    linear_combination (ε/2)*bound
  · gcongr; linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
