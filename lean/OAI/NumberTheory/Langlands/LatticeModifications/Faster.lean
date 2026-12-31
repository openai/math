module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedBasic

/-!
# Comparing speeds

Manuscript 4: the microscopic limit M → ∞. For mixed words allow
chips on different microscopic regimes as long as clearly separated.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {I J : Type*}

/-- A microscopic regime. -/
def BigMicro (U : UFrame I) (m : I → Micro) : Prop :=
  Tendsto (fun i => (m i).M) U.f atTop

/-- Separated microscales. -/
def FasterMicro (U : UFrame I) (m n : I → Micro) : Prop :=
  Tendsto (fun i => (n i).lg ^ 2 / (m i).lg) U.f (𝓝 0)

/-- The chip is faster. Either we have a shared microscopic regime
(using exact equality of the sequences for convenience) and a smaller exponent,
or we have a faster microscope. -/
def FasterChip (U : UFrame I) (x : Chip) (m : I → Micro) (y : Chip) (n : I → Micro) : Prop :=
  (m = n ∧ x.expo < y.expo) ∨ FasterMicro U m n

variable {U : UFrame I} {V : UFrame J} {m n s : I → Micro} {x y z : Chip}

lemma BigMicro.reindex (h : BigMicro U m) (r : V.Reindex U) : BigMicro V (m ∘ r) :=
  (Tendsto.comp h r.tendsto : Tendsto ((fun i => (m i).M) ∘ r) V.f atTop)

lemma BigMicro.lg (h : BigMicro U m) : Tendsto (fun i => (m i).lg) U.f atTop :=
  tendsto_log_atTop.comp h

lemma BigMicro.ci (h : BigMicro U m) : U.CI :=
  ⟨_, tendsto_nat_floor_atTop.comp h⟩

lemma exists_bigMicro (U : UFrame I) [U.CI] : ∃ m, BigMicro U m := by
  obtain ⟨f, h⟩ := UFrame.CI.exists_tendsto U
  refine ⟨fun i => ⟨(exp 1 + 1) + f i, ?_⟩, ?_⟩
  · exact (lt_add_one _).trans_le (le_add_of_nonneg_right (by positivity))
  · exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp h)

lemma FasterMicro.reindex (h : FasterMicro U m n) (r : V.Reindex U) :
    FasterMicro V (m ∘ r) (n ∘ r) := by
  have := Tendsto.comp h r.tendsto
  exact this

lemma FasterMicro.eventually_lt (h : FasterMicro U m n) :
    ∀ᶠ i in U.f, (n i).lg ^ 2 < (m i).lg := by
  filter_upwards [Tendsto.eventually h (gt_mem_nhds one_pos)] with i hi
  exact (div_lt_one (m i).lg_pos).mp hi

lemma FasterMicro.not_self (U : UFrame I) (m : I → Micro) : ¬ FasterMicro U m m := by
  intro h
  obtain ⟨i, hi⟩ := h.eventually_lt.exists
  exact hi.not_ge <| le_self_pow₀ (m i).lg_gt.le (by decide)

lemma FasterMicro.trans (h : FasterMicro U m n) (g : FasterMicro U n s) :
    FasterMicro U m s := by
  unfold FasterMicro at h ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [g.eventually_lt] with i hi
  exact div_le_div_of_nonneg_right
    (hi.le.trans (le_self_pow₀ (n i).lg_gt.le (by decide))) (m i).lg_pos.le

lemma FasterChip.same (h : x.expo < y.expo) : FasterChip U x m y m := Or.inl ⟨rfl, h⟩

lemma FasterMicro.chip (h : FasterMicro U m n) : FasterChip U x m y n := Or.inr h

lemma FasterChip.reindex (h : FasterChip U x m y n) (r : V.Reindex U) :
    FasterChip V x (m ∘ r) y (n ∘ r) := by
  rcases h with ⟨rfl, h⟩ | h
  · exact .same h
  · exact (h.reindex r).chip

lemma FasterChip.trans (h : FasterChip U x m y n) (g : FasterChip U y n z s) :
    FasterChip U x m z s := by
  rcases h with ⟨rfl, h⟩ | h <;> rcases g with ⟨rfl, g⟩ | g
  · exact .same (h.trans g)
  · exact g.chip
  · exact h.chip
  · exact (h.trans g).chip

lemma FasterChip.not_self (U : UFrame I) (x : Chip) (m : I → Micro) :
    ¬ FasterChip U x m x m := by
  rintro (⟨_, h⟩ | h)
  · exact lt_irrefl _ h
  · exact FasterMicro.not_self U m h

lemma FasterChip.asymm (h : FasterChip U x m y n) : ¬ FasterChip U y n x m :=
  fun g => not_self _ _ _ (h.trans g)

/-- A chip is fastest in a finite family. -/
def FastestChip {T : Type*} (U : UFrame I) (A : Finset T)
    (chip : T → Chip) (micro : T → I → Micro) (f : T) : Prop :=
  f ∈ A ∧ ∀ t ∈ A, t ≠ f → FasterChip U (chip f) (micro f) (chip t) (micro t)

variable {T : Type*} {A : Finset T} {chip : T → Chip} {micro : T → I → Micro} {f g : T}

lemma FastestChip.unique (h : FastestChip U A chip micro f)
    (h' : FastestChip U A chip micro g) : f = g := by
  by_contra hn
  exact (h.2 _ h'.1 (Ne.symm hn)).asymm (h'.2 _ h.1 hn)

lemma FastestChip.reindex (h : FastestChip U A chip micro f) (r : V.Reindex U) :
    FastestChip V A chip (fun t => micro t ∘ r) f :=
  ⟨h.1, fun _ ht hn => (h.2 _ ht hn).reindex r⟩

lemma exists_fastestChip (ha : A.Nonempty)
    (h : ∀ s ∈ A, ∀ t ∈ A, s ≠ t →
      FasterChip U (chip s) (micro s) (chip t) (micro t) ∨
      FasterChip U (chip t) (micro t) (chip s) (micro s)) :
    ∃ f, FastestChip U A chip micro f := by
  let : LE T := ⟨fun s t => FasterChip U (chip t) (micro t) (chip s) (micro s)⟩
  have : IsTrans T (· ≤ ·) := ⟨fun _ _ _ h₁ h₂ => FasterChip.trans h₂ h₁⟩
  obtain ⟨f, hf, hf'⟩ := Finset.exists_maximal ha
  refine ⟨f, hf, fun t ht hn => ?_⟩
  exact (h _ ht _ hf hn).elim (hf' ht) id

/-- Finer displacement cube than the other chip. The `eta`
margin is to fit border losses into a slight enlargement. -/
def Slimmer (U : UFrame I) (x : Chip) (m : I → Micro)
    (y : Chip) (n : I → Micro) : Prop :=
  Tendsto (fun i => x.side (m i) / (y.side (n i) * y.eta (n i))) U.f (𝓝 0)

lemma Slimmer.side (h : Slimmer U x m y n) :
    Tendsto (fun i => x.side (m i) / y.side (n i)) U.f (𝓝 0) :=
  squeeze_zero (fun _ => by positivity)
    (fun i => div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right (by positivity) (y.eta_le_one _))) h

lemma Slimmer.eventually_side_gt (h : Slimmer U x m y n) :
    ∀ᶠ i in U.f, x.side (m i) < y.side (n i) := by
  filter_upwards [h.side.eventually (gt_mem_nhds one_pos)] with i hi
  exact (div_lt_one (y.side_pos _)).mp hi

lemma Slimmer.reindex (h : Slimmer U x m y n) (r : V.Reindex U) :
    Slimmer V x (m ∘ r) y (n ∘ r) :=
  Tendsto.comp h r.tendsto

lemma BigMicro.eta (h : BigMicro U m) (x : Chip) :
    Tendsto (fun i => x.eta (m i)) U.f (𝓝 0) := by
  unfold Chip.eta
  cases x.radius with
  | none => exact tendsto_inv_atTop_zero.comp h.lg
  | some r => exact r.small.comp (tendsto_comap_iff.mpr h)

private lemma space (hm : BigMicro U m)
    {p q : ℝ} (p1 : 1 ≤ p) (pq : p < q) :
    ∀ᶠ i in U.f, exp (-((m i).lg ^ q)) ≤
      (m i).lg⁻¹ * (exp (-((m i).lg ^ p)) * (m i).lg⁻¹) := by
  have h : Tendsto (fun i => exp (log (m i).lg * (q - p))) U.f atTop :=
    (tendsto_exp_atTop.comp
      ((tendsto_log_atTop.comp hm.lg).atTop_mul_const (sub_pos.mpr pq)))
  filter_upwards [h.eventually (eventually_ge_atTop 3)] with i hi
  rw [← rpow_def_of_pos (m i).lg_pos, rpow_sub (m i).lg_pos] at hi
  have v := (le_div_iff₀ (by positivity)).mp hi
  have r : (m i).lg ≤ (m i).lg ^ p := by
    simpa using rpow_le_rpow_of_exponent_le (m i).lg_gt.le p1
  calc
    _ ≤ exp (-(m i).lg + (-((m i).lg ^ p) + -(m i).lg)) :=
      exp_le_exp.mpr (by linarith only [v,r])
    _ = _ := by rw [exp_add, exp_add, exp_neg (x := (m i).lg)]
    _ ≤ _ := by
      have : (exp (m i).lg)⁻¹ ≤ (m i).lg⁻¹ :=
        inv_anti₀ (m i).lg_pos (by linarith only [add_one_le_exp (m i).lg])
      gcongr

lemma BigMicro.thin (hm : BigMicro U m) (x : Chip) :
    Tendsto (fun i => x.side (m i) / x.eta (m i)) U.f (𝓝 0) := by
  cases hx : x.radius with
  | some r =>
    unfold Chip.side Chip.eta
    rw [hx]
    exact r.thin.comp (tendsto_comap_iff.mpr hm)
  | none =>
    have pow : 1 < x.bronzeExponent := lt_of_lt_of_le (by norm_num) x.bronzeExponent_lower
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (hm.lg.inv_tendsto_atTop)
    filter_upwards [space hm le_rfl pow] with i hi
    apply (div_le_iff₀ (x.eta_pos _)).mpr
    rw [x.side_canonical _ hx]
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply le_trans _ (x.eta_lower _)
    exact mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma slimmer_of_powers (hn : BigMicro U n)
    {p q : ℝ} (p1 : 1 ≤ p) (pq : p < q)
    (fast : ∀ᶠ i in U.f, x.side (m i) ≤ exp (-((n i).lg ^ q)))
    (slow : ∀ᶠ i in U.f, exp (-((n i).lg ^ p)) ≤ y.side (n i)) :
    Slimmer U x m y n := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    hn.lg.inv_tendsto_atTop
  filter_upwards [fast, slow, space hn p1 pq] with i f s w
  apply (div_le_iff₀ (by positivity)).mpr
  change _ ≤ (n i).lg⁻¹ * _
  refine (f.trans w).trans ?_
  gcongr
  exact y.eta_lower _

lemma FasterChip.slimmer (h : FasterChip U x m y n)
    (hn : BigMicro U n) (hx : x.radius = none) :
    Slimmer U x m y n := by
  rcases h with ⟨rfl,e⟩ | h
  · have lt : y.bronzeExponent < x.bronzeExponent := by
      unfold Chip.bronzeExponent
      linarith only [e]
    apply slimmer_of_powers hn
      ((by norm_num : (1:ℝ) ≤ 7.52).trans y.bronzeExponent_lower) lt
      (Eventually.of_forall fun i => (x.side_canonical _ hx).le)
    refine Eventually.of_forall fun i => ?_
    unfold Chip.side
    cases y.radius with
    | none => exact le_rfl
    | some r =>
      refine le_trans ?_ (r.lower _)
      exact exp_le_exp.mpr (neg_le_neg
        (rpow_le_rpow_of_exponent_le (m i).lg_gt.le
          (le_trans (by norm_num) y.bronzeExponent_lower)))
  · refine slimmer_of_powers hn (q := 10) (p := 7.54)
      (by norm_num) (by norm_num) ?_ (Eventually.of_forall fun _ => y.side_lower _)
    filter_upwards [h.eventually_lt] with i hi
    rw [x.side_canonical _ hx]
    apply exp_le_exp.mpr
    apply neg_le_neg
    calc
      _ = ((n i).lg ^ 2) ^ (5:ℝ) := by rw [← rpow_natCast_mul (n i).lg_pos.le]; norm_num
      _ ≤ (m i).lg ^ (5:ℝ) := by gcongr
      _ ≤ _ := rpow_le_rpow_of_exponent_le (m i).lg_gt.le
        (le_trans (by norm_num) x.bronzeExponent_lower)

end OAI.NumberTheory.Langlands.LatticeModifications
