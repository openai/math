module

public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Gears
public import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Growth in microscopic regimes

Estimates in a form also intended as hints to the `growth` tactic. The
`scale` hint has the basic setup for such comparisons. Most others are
two-sided bounds with explicit room. Use just the relevant ones in addition.
-/

open Filter Real Topology

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Analysis.Langlands

variable {I : Type*} {U : UFrame I} {m : I → Micro}

lemma huge_of_big {a : I → ℝ} (ha : Tendsto a U.f atTop) : Huge (U.cls a) :=
  huge_iff.mpr fun k => (U.cls_lt ..).mpr (ha.eventually (eventually_gt_atTop (k : ℝ)))

namespace BigMicro

variable (h : BigMicro U m)
include h

lemma scale :
    Huge (U.cls fun i => (m i).lg) ∧
    ∀ᶠ i in U.f, (m i).M = exp (m i).lg :=
  ⟨huge_of_big h.lg, Eventually.of_forall fun _ => (Micro.exp_lg _).symm⟩

lemma gain :
    ∀ᶠ i in U.f, exp ((m i).lg ^ 8) ≤ (m i).gain ∧
      (m i).gain ≤ exp (2 * (m i).lg ^ 8) := by
  have blur := Eventually.of_forall (f := U.f) fun i =>
    And.intro (Speed.dyad_pos (-((m i).lg ^ 8))) (And.intro
      (Speed.lt_log_dyad (-((m i).lg ^ 8))) (Speed.log_dyad_le (-((m i).lg ^ 8))))
  apply Eventually.and <;>
    growth unfold [Micro.gain, Micro.pulse, Micro.smoothBlur] [h.scale, blur]

omit h in
lemma side (_ : BigMicro U m) (x : Chip) :
    ∀ᶠ i in U.f, exp (-((m i).lg ^ (7.54 : ℝ))) ≤ x.side (m i) ∧
      x.side (m i) ≤ 1 :=
  Eventually.of_forall fun _ => ⟨x.side_lower _, x.side_le_one _⟩

lemma amp (x : Chip) :
    ∀ᶠ i in U.f, 1 / (m i).lg ≤ x.amp (m i) ∧
      x.amp (m i) ≤ (m i).lg ^ (-0.01 : ℝ) := by
  filter_upwards [h.lg.eventually (eventually_ge_atTop 1)] with i hi
  rw [one_div, ← rpow_neg_one]
  constructor <;> apply rpow_le_rpow_of_exponent_le hi <;> linarith [x.expo_min,x.expo_max]

lemma speed (x : Chip) :
    ∀ᶠ i in U.f, (m i).M ^ 2 / (m i).lg ≤ x.speed (m i) ∧
      x.speed (m i) ≤ (m i).M ^ 2 := by
  apply Eventually.and <;> growth unfold [Chip.speed] [h.scale,h.amp x]

lemma scan (q : Gears) (x : Chip) :
    ∀ᶠ i in U.f, (m i).lg ^ (-26 : ℝ) ≤ q.scan x (m i) ∧
      q.scan x (m i) ≤ (m i).lg ^ (-25 : ℝ) := by
  obtain ⟨c,p,hc⟩ := q.lam_bdd
  have lam : ∀ᶠ i in U.f, c ≤ q.lam (m i) ∧ q.lam (m i) ≤ c⁻¹ :=
    Eventually.of_forall fun _ => hc _
  have wt := Eventually.of_forall (f := U.f) fun i =>
    And.intro ((m i).le_wt (x.smoothW_pos (m i))) ((m i).wt_le (x.smoothW_pos (m i)))
  apply Eventually.and <;>
    growth unfold [Gears.scan, Chip.smoothW] [h.scale,h.amp x,p,lam,wt]

lemma density (q : Gears) (x : Chip) (hg : 0 < q.g) :
    ∀ᶠ i in U.f, exp ((m i).lg ^ 8) ≤ q.density x (m i) ∧
      q.density x (m i) ≤ exp ((m i).lg ^ (8.1 : ℝ)) := by
  apply Eventually.and <;>
    growth unfold [Gears.density] [h.scale,h.gain,h.scan q x,hg,q.haar_pos,pi_pos]

lemma mu (q : Gears) (x : Chip) (hg : 0 < q.g) :
    ∀ᶠ i in U.f, exp (-((m i).lg ^ (7.6 : ℝ))) ≤ q.mu x (m i) ∧
      q.mu x (m i) ≤ q.haar := by
  apply Eventually.and
  · growth unfold [Gears.mu] [h.scale,h.side x,hg,q.haar_pos]
  · exact Eventually.of_forall fun i =>
      mul_le_of_le_one_right q.haar_pos.le
        (pow_le_one₀ (by positivity) (x.side_le_one (m i)))

lemma tail_mass :
    ∀ᶠ i in U.f,
      exp (-((m i).M ^ (2.1 : ℝ))) ≤ (m i).mass ∧
      (m i).mass ≤ (m i).tail ∧ (m i).tail ≤ exp (-((m i).M ^ 2)) := by
  have tail : ∀ᶠ i in U.f,
      exp (-((m i).M ^ (2.05 : ℝ))) ≤ (m i).tail ∧
      (m i).tail ≤ exp (-((m i).M ^ 2)) := by
    apply Eventually.and <;> growth unfold [Micro.tail,Micro.peak,Micro.nu] [h.scale,pi_pos]
  simp_rw [Micro.mass, Micro.card_leaf]
  apply Eventually.and
  · growth unfold [Micro.trunc] [h.scale,tail]
  · apply Eventually.and
    · growth [h.scale,tail]
    · exact tail.mono (fun _ => And.right)

lemma speed_top (x : Chip) : Tendsto (fun i => x.speed (m i)) U.f atTop := by
  apply tendsto_atTop.2
  intro r
  growth [h.scale,h.speed x]

lemma side_small (x : Chip) : Tendsto (fun i => x.side (m i)) U.f (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun _ => x.side_pos _)⟩
  exact squeeze_zero (fun _ => by positivity)
    (fun i => le_div_self (by positivity) (x.eta_pos _) (x.eta_le_one _)) (h.thin x)

lemma boost_top (q : Gears) (x : Chip) {d : ℕ} (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => q.boost d r x (m i)) U.f atTop := by
  apply tendsto_atTop.2
  intro t
  growth unfold [Gears.boost,Gears.mu] [h.scale,h.side x,h.speed x,q.haar_pos,hd,hr]

end BigMicro

namespace FasterChip

variable {x y : Chip} {n : I → Micro}
  (h : FasterChip U x m y n) (hm : BigMicro U m) (hn : BigMicro U n)
include h hm hn

lemma gap :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in U.f,
        (m i).lg ^ δ * y.speed (n i) ≤ x.speed (m i) := by
  rcases h with ⟨rfl,e⟩ | fast
  · obtain ⟨δ,p,lt⟩ := exists_between (show (0:ℝ) < y.expo-x.expo by linarith)
    refine ⟨δ,p,Eventually.of_forall fun i => ?_⟩
    rw [Chip.speed,Chip.speed,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Chip.amp,Chip.amp, ← rpow_add (m i).lg_pos]
    exact rpow_le_rpow_of_exponent_le (m i).lg_gt.le (by linarith)
  · refine ⟨1,by norm_num,?_⟩
    growth [hm.scale,hn.scale,hm.speed x,hn.speed y,fast.eventually_lt]

lemma speed :
    Tendsto (fun i => y.speed (n i) / x.speed (m i)) U.f (𝓝 0) := by
  obtain ⟨δ,p,e⟩ := h.gap hm hn
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  simp only [dist_zero_right,Real.norm_eq_abs]
  growth [hm.scale,p,e,hn.scale,hn.speed y,hp]

lemma eventually_speed_lt : ∀ᶠ i in U.f, y.speed (n i) < x.speed (m i) := by
  filter_upwards [(h.speed hm hn).eventually (gt_mem_nhds one_pos)] with i hi
  exact (div_lt_one (x.speed_pos _)).mp hi

end FasterChip

lemma Slimmer.boost {x y : Chip} {n : I → Micro} (f : Slimmer U x m y n)
    (h : FasterChip U x m y n) (hm : BigMicro U m) (hn : BigMicro U n)
    (q : Gears) {d : ℕ} (hd : 0 < d) (r s : ℝ) :
    Tendsto (fun i => q.boost d s y (n i) / q.boost d r x (m i)) U.f (𝓝 0) := by
  have t := (((h.speed hm hn).pow d).mul (f.side.pow q.g)).const_mul (s/r)
  rw [zero_pow hd.ne',zero_mul,mul_zero] at t
  apply t.congr'
  refine Eventually.of_forall fun i => ?_
  by_cases hr : r = 0
  · simp [Gears.boost,hr]
  unfold Gears.boost Gears.mu
  simp only [div_pow]
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications
