module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FrostProof
import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeTest
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Heated detectors

Here the negative-testing slots can be a small fraction of the bank. Make no
attempt at constant loss/cost: even throwing away all information from the other
slots suffices.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Quake EN MGL Compression Real Filter

private lemma blank {K : LabelKit} {G : Geo K} {A : Lab K} {I : Type}
    {r E c : ℝ} (h : |E| ≤ c) (o : State G A)
    (y : I → ℝ → State G A) (i : I) :
    NegativeTest r E c 0 o y i := by
  let z : Thorn G A := ⟨A, 0, o ⊗ₑ 0⟩
  have en (x) : z.energy x = dist o x^2 := by
    simp [z, Thorn.energy, dist_comm]
  refine ⟨z, 0, by linarith [(abs_le.mp h).2], ?_, ?_, ?_⟩
  · simp [en]; linarith [(abs_le.mp h).1]
  · simp [Thorn.pulse, en]
  · simp [Thorn.pulse, en]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
variable {P : l.geometry.Foot} {a : Arena l}
variable {t : Tuner} {B L k₀ s : ℝ} {k : ℕ}

private lemma sparse [ThermalAPI]
    (hs : 1 < s)
    (hb : 0 < a.big) (hg : 0 < a.gap)
    (hc : a.cost ≤ s ^ (1.65:ℝ))
    (hc' : a.gap ≤ s ^ (1.65:ℝ))
    (hs' : s ^ (-1.9:ℝ) * s ^ (1.65:ℝ) ≤
      (s ^ (-0.05:ℝ) * a.gap)^2 / 2000)
    (ht : thermalC + 2 ≤ (Ink.zoom s).lg)
    (ha : a.Armed B L k₀ (Ink.zoom s))
    (hr : ∀ {K : LabelKit} {A : RateAtlas K}
      (f : Setup A t S.chassis s), (∀ j, f.level j ≤ s^(0.25:ℝ)) →
       f.band.Signal (body s) L k₀ (fun j => Ink.resolution s (f.level j)))
    {Z : Finset (Offset S.n F)}
    {d : Offset S.n F}
    (hz : ∀ g ∈ Z, l.geometry.shift P.base (d * g) ∈ a.D)
    (hsep : ∀ {q : l.Quake} {s' : Bool} {x y : q.Site s'}
       {g₁ g₂ : Z}, g₁ ≠ g₂ →
       x.label = l.geometry.shift P.base (d * g₁.val) →
       y.label = l.geometry.shift P.base (d * g₂.val) →
       ¬ Site.Shadow a.U (a.big * Ink.resolution s k) x y) :
    CinderSparse P a.n B t s k Z d := by
  intro K G A Q hq y hy i mass hm I _ φ f M hM ok loss δ hd
  have hs0 : 0 < s := by linarith
  refine ⟨mass * s ^ (-1.9:ℝ), (le_max_right ..).trans hd,
    fun _ => (le_max_left ..).trans hd, ?_⟩
  refine ⟨mass * s ^ (1.65:ℝ), mass * s ^ (-0.05:ℝ) * a.gap,
    fun _ => True, by positivity, ?_, ?_,
    fun _ _ _ _ _ _ => Or.inl trivial, ?_, fun _ _ h => False.elim (h trivial)⟩
  · gcongr
    exact mul_le_of_le_one_right hm.le (Real.rpow_le_one_of_one_le_of_nonpos hs.le (by norm_num))
  · linear_combination mass^2 * hs'
  intro z _
  let pay (j : y.g.Part i) := if j ∈ M then a.gap else 0
  refine (Band.negative y.m y.g i f pay z (cost := s ^ (1.65:ℝ)) ?_).mono le_rfl ?_
  · intro j
    have hw := y.R.wt_pos y.m j.val.1
    by_cases hj : j ∈ M
    · obtain ⟨hl,hm,q,b,c,o,hc',v,d,hx⟩ := ok j hj
      choose x hx he hf using hx
      simp only [hf, pay, ite_eq_left hj]
      have comb := (hr y hy).note_combat ha y.m hq o hc' v d j.val
      have allows (u) : a.Allows (x u) :=
        ⟨((x u).plate_thick _).mpr (hx u),
          (he u).symm ▸ hz (φ u) (φ u).2⟩
      refine (comb.negative x z allows (g := a.gap) (Or.inr ⟨le_rfl,hm,?_⟩)).mono
        (mul_le_mul_of_nonneg_left hc hw.le) le_rfl
      rintro u ne ⟨w,h1,h2,h3⟩
      apply hsep (φ.injective.ne ne.symm) (he z) (he u)
        ⟨w,h1,S.chart.cube_mono ?_ h2,h3⟩
      exact mul_le_mul_of_nonneg_left (Ink.resolution_mono hs.le hl) hb.le
    · simp only [pay, ite_eq_right hj, mul_zero]
      apply blank
      rw [abs_mul, abs_of_pos hw]
      apply mul_le_mul_of_nonneg_left _ hw.le
      obtain ⟨-, -, -, _, -, hv, -⟩ := (hr y hy).ready j.val
      have disp := hv.disp (w := 1) (hq.good 1) ht
      unfold Band.variance
      rw [abs_of_nonneg ((show (0:ℝ) ≤ _ from ?_).trans disp.1)]
      refine disp.2.trans ?_
      rw [show y.band.zoom = Ink.zoom s from rfl, Ink.zoom_lg hs,
        ← Real.rpow_mul_natCast hs0.le]
      norm_num
      positivity
  · simp only [pay, mul_ite, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hM hg.le

private lemma budget_lg {m : Micro} (h : Budget m s) : s^2 ≤ m.lg := by
  have hp := m.lg_gt
  have hl := Real.log_pos hp
  refine h.avail.trans ?_
  unfold Micro.trunc
  push_cast
  by_cases hn : 0 ≤ log (log m.lg)
  · linarith [Nat.floor_le hn, log_le_sub_one_of_pos m.lg_pos, log_le_sub_one_of_pos hl]
  · rw [Nat.floor_of_nonpos (not_le.mp hn).le]
    simpa using hp.le

private lemma net_count (d : ℕ) {M : ℝ} (hp : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∀ m, Budget m s →
      M ≤ pot m.M 0.0001 * Ink.resolution s k ^ d := by
  obtain ⟨b,hb,h⟩ : ∃ b > 0, log M + d * log 2 ≤ b :=
    ⟨_, lt_max_of_lt_left one_pos, le_max_right ..⟩
  filter_upwards [eventually_ge_atTop ((9*d + b) / 0.0001)] with s hs k m hm
  rw [← log_le_log_iff hp (mul_pos (pot_pos ..) (pow_pos (Ink.resolution_pos ..) _)),
    log_mul (pot_pos ..).ne' (pow_pos (Ink.resolution_pos ..) _).ne', log_pow,
    pot, log_exp, Real.rpow_def_of_pos m.M_pos]
  change _ ≤ exp (m.lg * _) + _
  have hs0 : 0 < s := lt_trans one_pos hm.one_lt
  rw [div_le_iff₀ (by norm_num)] at hs
  linear_combination
    h + b * hm.one_lt.le + s * hs + 0.0001 * budget_lg hm +
    (d:ℝ) * Ink.log_resolution_low (k := k) hm.one_lt.le +
    add_one_le_exp (m.lg * 0.0001)

private lemma color_count (d : ℕ) (hd : 0 < d) (M : ℝ) :
    ∀ᶠ s : ℝ in atTop,
      M ≤ (⌊s^(60*d)⌋₊:ℝ) * (s^(-50:ℝ))^d := by
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_pow_atTop (by positivity :
    10*d ≠ 0)).eventually (eventually_ge_atTop (M+1))] with s hs (h : M+1 ≤ s ^ _)
  have hs0 : 0 < s := by linarith
  have h1 : (s ^ (-50:ℝ))^d ≤ 1 :=
    pow_le_one₀ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num))
  rw [show s^(10*d) = s ^ (60*d) * (s ^ (-50:ℝ))^d by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
    push_cast
    ring_nf] at h
  linear_combination h + h1 + ((s ^ (-50:ℝ))^d) * (Nat.lt_floor_add_one (s^(60*d))).le

private lemma little_mesh (T : ℝ → Prop) (h : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), T r) :
    ∀ᶠ s in atTop, ∀ k, T (Ink.resolution s k) := by
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp h)
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (-log d / 5)] with s hs hh k
  refine h ?_ (Ink.resolution_pos ..)
  rw [Real.dist_eq, sub_zero, abs_of_pos (Ink.resolution_pos ..),
    ← Real.log_lt_log_iff (Ink.resolution_pos ..) hd]
  linarith [Ink.log_resolution_high hs k]

private lemma slots (cost gap : ℝ) (hg : 0 < gap) :
    ∀ᶠ s : ℝ in atTop,
      cost ≤ s ^ (1.65:ℝ) ∧ gap ≤ s ^ (1.65:ℝ) ∧
      s ^ (-1.9:ℝ) * s ^ (1.65:ℝ) ≤
        (s ^ (-0.05:ℝ) * gap)^2 / 2000 := by
  have cp := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1.65)
  filter_upwards [eventually_gt_atTop 0, cp.eventually (eventually_ge_atTop cost),
    cp.eventually (eventually_ge_atTop gap),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.15)).eventually
      (ge_mem_nhds (show 0 < gap^2/2000 from by positivity))]
    with s hs hc hg h
  refine ⟨hc,hg,?_⟩
  rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs,
    show (-1.9:ℝ)+1.65 = (-0.05)*(2:ℕ) + (-0.15) by norm_num,
    Real.rpow_add hs]
  gcongr

public theorem cinderLaw [ThermalAPI] [HaveLocale] [HaveTrajectory]
    (snd : Sound S t L) (arm : ArmedLaw l) : CinderLaw l t := by
  intro n B J hj hj' P hP
  obtain ⟨U,h1,hU,arm⟩ := arm n B
  obtain ⟨big,hb,gap,hg,arm⟩ := arm L snd.pos
  obtain ⟨cost,_,arm⟩ := arm 1 one_pos
  obtain ⟨small,_,arm⟩ := arm 1 one_pos
  obtain ⟨C,hc,layers⟩ := drift_stencil (J := J) ⟨hj,hj'⟩ h1 hU hb
  obtain ⟨V,hV,cv,layers⟩ := layers hP
  obtain ⟨k₀,arm⟩ := arm _ (footprint_compact P cv)
  let a : Arena l := ⟨n, footprint P V, U, big, gap, 1, cost, 1, small⟩
  refine ⟨V,hV,?_⟩
  filter_upwards [eventually_gt_atTop 1, slots cost gap hg, snd.ink k₀,
    (tendsto_comap_iff.mpr Ink.tendsto_zoom_M).eventually arm,
    ((tendsto_log_atTop.comp Ink.tendsto_zoom_M)).eventually
      (eventually_ge_atTop (thermalC + 2)),
    little_mesh _ layers, color_count S.g S.g_pos C, net_count S.g hc]
    with s hs hcost hsnd (ha : a.Armed B L k₀ (Ink.zoom s)) ht hpack hsize hcount
  intro k M hM
  have hs0 : 0 < s := lt_trans one_pos hs
  obtain ⟨Z,hZ,cheap⟩ := hpack k (s ^ (-50:ℝ))
    ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos hs.le (by norm_num)⟩
    (cinderCount S s) hsize M hM
  refine ⟨Z, hZ.cover, fun i ↦ ⟨hZ.sub i,
    fun m hm ↦ le_of_mul_le_mul_right ((cheap i).trans (hcount k m hm))
      (pow_pos (Ink.resolution_pos ..) _), ?_⟩⟩
  intro d hd
  refine sparse (a := a) hs hb hg hcost.1 hcost.2.1 hcost.2.2 ht ha hsnd ?_ ?_
  · exact fun g h ↦ ⟨_,Set.mul_mem_mul hd (hM (hZ.sub i h)),rfl⟩
  · exact fun ne hx hy ↦ (hZ.separate hd ne hx hy).1

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
