module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fat
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WidePeels
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Bandwidth of chassis messages

Paper 4, input to `shell:active`. Use the full width of each row's
sampling component (up to fixed constants simultaneous over the
finitely many possible axis sets). Extra kick and smooth sign
don't interfere: they go in an auxiliary coordinate.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof

open Real Filter Compression

variable {m : Micro}

/-- Convenient absolute size assumption. -/
private def Big (m : Micro) := 2 ^ 1000 ≤ m.lg

private theorem fits (big : Big m) {t : Tuner} {ι : Type} [Fintype ι]
    (h : (t.width ι).C ≤ m.lg) : t.Fits m ι := by
  unfold Big at big
  unfold Tuner.Fits Micro.bits
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp, log_pow]
  growth [big, h, (t.width ι).one_le, Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)<2 by norm_num)]

private theorem card (big : Big m) : log (Nat.card m.msgLab) ≤ m.lg ^ 220 := by
  change log (Nat.card (Bool × Fin (2 ^ m.bits))) ≤ _
  rw [Nat.card_prod, Nat.card_fin]
  have : Nat.card Bool = 2 := by simp
  rw [this]
  push_cast
  unfold Big at big
  growth unfold [Micro.bits] [big]

private theorem snap (big : Big m) (x : ℝ)
    (lo : x ≤ -(m.lg ^ 5)) (hi : -(m.lg ^ 9) ≤ x) :
    -log (Speed.dyad x) ∈ Set.Icc (m.lg ^ 5) (m.lg ^ 10) := by
  unfold Big at big
  constructor
  · linarith [Speed.log_dyad_le x]
  growth [big, Speed.lt_log_dyad x, hi]

private theorem det (b : Big m) :
    -log m.detBlur ∈ Set.Icc (m.lg ^ 5) (m.lg ^ 10) := by
  have big : 2 ^ 1000 ≤ m.lg := b
  apply snap b
  all_goals
    growth unfold [Micro.gain, Micro.pulse, Micro.smoothBlur]
      [big, Speed.dyad_pos (-(m.lg ^ 8)), Speed.lt_log_dyad (-(m.lg ^ 8)),
        Speed.log_dyad_le (-(m.lg ^ 8))]

private theorem sep (big : Big m) {σ K : ℝ}
    (hs : m.lg ^ 5 ≤ -log σ)
    (hp' : 1 ≤ K) (hk : K ≤ m.bandwidth) :
    K * σ ≤ exp (-(m.lg ^ 4)) := by
  unfold Big at big
  growth unfold [Micro.bandwidth] [big, hs, hp', hk]

private theorem smooth (big : Big m) {t : Tuner} (hd : (t.d.val : ℝ) ≤ m.lg) :
    - log (t.scale m).η ≤ m.lg ^ 12 := by
  change -log (1 / ((t.d.val : ℝ) * m.smoothQ.val)) ≤ _
  unfold Big at big
  growth [big, hd, m.log_smoothQ_lt, m.smoothQ.property, t.d.property]

private def GoodBlur (m : Micro) (σ : ℝ) : Prop :=
    -log σ ∈ Set.Icc (m.lg ^ 5) (m.lg ^ 10)

private theorem blurs (b : Big m) :
    GoodBlur m m.smoothBlur ∧ GoodBlur m m.ordinaryBlur ∧
      GoodBlur m m.finerBlur ∧ GoodBlur m m.oscBlur := by
  have big : 2 ^ 1000 ≤ m.lg := b
  refine ⟨snap b _ ?_ ?_, snap b _ ?_ ?_, snap b _ ?_ ?_, snap b _ ?_ ?_⟩ <;>
    growth [big]

private theorem peel_err (big : Big m) :
    (exp (-(m.lg ^ 10)))⁻¹ * (m.bandwidth * (exp (-(m.lg ^ 102)) + exp (-(m.lg ^ 102)))) ≤
      exp (-(m.lg ^ 4)) := by
  unfold Big at big
  growth unfold [Micro.bandwidth] [big]

private theorem size_bound (big : Big m) {C : ℝ} (p : 1 ≤ C) (h : C ≤ m.lg) :
    m.bandwidth * (C * (m.lg ^ 102)^2) + m.pulse ≤ exp (m.lg ^ 10) := by
  unfold Big at big
  growth unfold [Micro.bandwidth, Micro.pulse] [big, p, h]

variable {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner)

private theorem blur (big : Big m) (l) (r : h.Row m l) (i) :
    GoodBlur m ((h.msg t m l r).σ i) := by
  change GoodBlur m (h.blur m l r i)
  obtain ⟨s, o, f, a⟩ := blurs big
  cases l with
  | none =>
    rcases r with _ | (_|_)
    · rw [Chassis.blur]; split <;> assumption
    · exact det big
    · exact a
  | some =>
    rw [Chassis.blur]; split <;> assumption

private theorem kick (l) (r : h.Row m l) : ‖h.kick m l r‖ ≤ m.pulse := by
  cases l with
  | none =>
    cases r with
    | inl j =>
      rw [Chassis.kick, pi_norm_le_iff_of_nonneg m.pulse_pos.le]
      intro i
      split
      · exact (Real.norm_of_nonneg m.pulse_pos.le).le
      · simpa using m.pulse_pos.le
    | inr j =>
      rw [Chassis.kick, norm_zero]
      exact m.pulse_pos.le
  | some =>
    rw [Chassis.kick, norm_zero]
    exact m.pulse_pos.le

private def noiseSplit (m : Micro) :
    (m.sampleLab × Unit × Bool) ≃ m.msgLab where
  toFun x := (x.2.2, x.1)
  invFun y := (y.2, (), y.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem wide (big : Big m) (l) (r : h.Row m l)
    (w : (t.width (h.Axis m l r)).C ≤ m.lg) :
    (h.msg t m l r).Peels (m.bandwidth / (t.width (h.Axis m l r)).C)
      (exp (-(m.lg ^ 4))) (m.lg ^ 220) := by
  let D := t.width (h.Axis m l r)
  have size : D.C * m.lg ^ 102 + 1 ≤ m.lg ^ 220 := by
    unfold Big at big
    growth [big, w, D.one_le]
  intro Z _ _
  refine Msg.Peels.mono
    (Msg.peels_of_fine (h.msg t m l r) D m.bandwidth_pos (one_le_pow₀ m.lg_gt.le)
      (exp_pos _) ?_ (noiseSplit m) (t.base m _)
      (fun b => (if b then h.kick m l r else -h.kick m l r, ()))
      ?_ (fun _ _ _ => rfl) ?_) le_rfl (peel_err big) size (Z := Z)
  · intro i
    rw [← Real.le_log_iff_exp_le ((h.msg_valid t m l r).pos i)]
    exact neg_le.mp (blur h t big l r i).2
  · simpa only [WideSample, Tuner.base, inv_smul_smul₀ m.bandwidth_pos.ne'] using
      (t.sample_spec m _ (fits big w)).1
  · intro s hs x x' b b' y
    rw [h.bit_of_smooth t m l r hs]
    rfl

private theorem ripe (big : Big m) (l) (r : h.Row m l)
    (w : (t.width (h.Axis m l r)).C ≤ m.lg)
    (d : (Nat.card (h.Axis m l r) : ℝ) ≤ m.lg)
    (e : (t.d.val : ℝ) ≤ m.lg)
    (K : ℝ) (kl : 1 ≤ K) (ku : 100 * K ≤ m.bandwidth / (t.width (h.Axis m l r)).C) :
    RipeAt m K (h.msg t m l r) := by
  have ks : K ≤ m.bandwidth := le_trans (by linarith) (ku.trans
    (div_le_self m.bandwidth_pos.le (t.width _).one_le))
  refine {
    valid := h.msg_valid t m l r
    dim_pos := Nat.card_pos
    dim_le := d
    logs := blur h t big l r
    smooth := ?_
    k_ok := ⟨kl, ks.trans (exp_le_exp.mpr (pow_le_pow_right₀ m.lg_gt.le (by decide)))⟩
    separation := fun i => sep big (blur h t big l r i).1 kl ks
    peels := Msg.Peels.mono (wide h t big l r w) ku le_rfl le_rfl
    size := card big }
  cases l with
  | none =>
    cases r with
    | inl j =>
      intro s hs
      rcases Option.some.inj hs with rfl
      exact ⟨e, smooth big e⟩
    | inr =>
      intro s hs
      contradiction
  | some =>
    intro s hs
    contradiction

private theorem size (big : Big m) (l) (r : h.Row m l)
    (w : (t.width (h.Axis m l r)).C ≤ m.lg) (j) :
    ‖((h.msg t m l r).m j).1‖ ≤ exp (m.lg ^ 10) := by
  apply le_trans (norm_add_le ..)
  apply le_trans _ (size_bound big (t.width _).one_le w)
  apply add_le_add
  · rw [Tuner.base, norm_smul, Real.norm_of_nonneg m.bandwidth_pos.le]
    exact mul_le_mul_of_nonneg_left ((t.sample_spec m _ (fits big w)).2 _) m.bandwidth_pos.le
  · split
    · exact kick h ..
    · rw [norm_neg]
      exact kick h ..

private theorem sizes (big : Big m) {B : ℝ} (p : 1 ≤ B) (w : B ≤ m.lg) :
    1 ≤ m.coarse ∧ m.coarse ≤ (100 * B)⁻¹ * m.bandwidth := by
  unfold Big at big
  constructor <;> growth unfold [Micro.coarse, Micro.bandwidth] [p, w, big]

private theorem ready :
    ∃ b > (0 : ℝ), ∀ᶠ m in comap Micro.M atTop, ∀ l r,
      RipeAt m (b * m.bandwidth) (h.msg t m l r) ∧ Ripe m (h.msg t m l r) ∧
      ∀ j, ‖((h.msg t m l r).m j).1‖ ≤ exp (m.lg ^ 10) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => max (t.width (h.Ax i)).C
    (Nat.card (h.Ax i) : ℝ)).bddAbove
  have bound i := max_le_iff.mp (hB (Set.mem_range_self i))
  have p := (t.width _).one_le.trans (bound none).1
  have pos : 0 < B := by linarith
  have lim : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    tendsto_log_atTop.comp tendsto_comap
  refine ⟨_, show 0 < (100 * B)⁻¹ by positivity, ?_⟩
  filter_upwards [lim.eventually (eventually_ge_atTop (2^1000)),
    lim.eventually (eventually_ge_atTop B),
    lim.eventually (eventually_ge_atTop (t.d.val : ℝ))] with m big lg d l r
  obtain ⟨w, a⟩ := bound (h.summand m l r)
  obtain ⟨lo, hi⟩ := sizes big p lg
  have z := ripe h t big l r (w.trans lg) (a.trans lg) d _ (lo.trans hi) (by
    apply le_trans _ (div_le_div_of_nonneg_left m.bandwidth_pos.le
      (lt_of_lt_of_le zero_lt_one (t.width _).one_le) w)
    exact le_of_eq (by field_simp))
  exact ⟨z, z.mono lo hi, size h t big l r (w.trans lg)⟩

public theorem fatProof : FatAPI where
  ripe_msg h t := by
    obtain ⟨b, p, H⟩ := ready h t
    exact ⟨b, p, H.mono fun _ s l r => (s l r).1⟩

public theorem ripeProof : RipeAPI where
  ripe_msg h t := by
    obtain ⟨_, _, H⟩ := ready h t
    exact H.mono fun _ s l r => (s l r).2.1
  msg_size h t := by
    obtain ⟨_, _, H⟩ := ready h t
    exact H.mono fun _ s l r => (s l r).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
