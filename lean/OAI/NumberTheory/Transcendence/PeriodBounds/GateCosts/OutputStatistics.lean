module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RegisterStatistics

/-!
# Output statistics

Independent repetitions, across arbitrarily many sites with
a fixed output alphabet, give the requisite concentration on
the exponential scale (in B).

Credits: modified parts of OAI.NumberTheory.Transcendence.Schanuel.D.Compression.Block
and OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law; see also Entropic.P.Defs and D.Compression.Block;
all project credits apply.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Powder
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Compression OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet unitInterval

section Variance
open Real

variable {L : Type} {n : ℕ}

lemma pi_second (p : Fin n → Law L) (f : Fin n → L → ℝ)
    (h : ∀ i, (p i).avg (f i) = 0) :
    (Law.pi p).avg (fun x => (∑ i, f i (x i)) ^ 2) = ∑ i, (p i).avg (fun x => f i x ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((p 0).prod (Law.pi fun i => p (Fin.succ i))).map
        (fun x => Fin.cons x.1 x.2) = Law.pi p := by
      refine Law.map_equiv_eq _ _ (Fin.consEquiv (fun _ => L)) fun x => ?_
      simp [Fin.prod_univ_succ]
    rw [← e, Law.avg_map, Law.avg_prod]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq, Law.avg_add,
      Law.avg_const, Law.avg_const_mul]
    rw [ih _ _ (fun i => h _), Law.avg_mul_const, Law.avg_const_mul, h]
    ring

private lemma single [Finite L] (p : Law L) :
    p.avg (fun x => (-log (p.weight x) - p.ent) ^ 2) ≤
      2 * Nat.card L * log p.supp.card := by
  have pos := Finset.card_pos.mpr p.nonempty
  calc
    _ ≤ p.avg (fun x => (-log (p.weight x)) ^ 2) := by
      simp_rw [sub_sq, Law.avg_add, Law.avg_sub, Law.avg_mul_const,
        Law.avg_const_mul, Law.avg_const]
      rw [← Law.ent]
      linarith only [sq_nonneg p.ent]
    _ ≤ ∑ x ∈ p.supp, 2 * (1 - p.weight x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [smul_eq_mul]
      have a := Law.mem_supp_pos.mp hx
      have b := neg_nonneg.mpr (log_nonpos a.le (p.weight_le_one x))
      have t := quadratic_le_exp_of_nonneg b
      rw [exp_neg, exp_log a, ← one_div, le_div_iff₀ a] at t
      linarith only [t, mul_nonneg a.le b]
    _ = 2 * p.supp.card * (1 - (p.supp.card : ℝ)⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, p.total, Finset.sum_const,
        nsmul_one, mul_assoc, mul_sub (p.supp.card : ℝ), mul_one, mul_inv_cancel₀ (by positivity)]
    _ ≤ _ := by
      have h := one_sub_inv_le_log_of_pos (x := p.supp.card) (by positivity)
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans
        (mul_le_mul_of_nonneg_right ?_ (log_nonneg (by exact_mod_cast pos)))
      let := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card]
      gcongr
      exact Finset.card_le_univ _

private lemma second [Digit] {V : Type} [Alphabet V] [Finite L]
    (z : V → (Fin n → L)) (p : Fin n → Law L)
    (hp : (unif _).map z = Law.pi p) :
    loss z (shannon z) ^ 2 ≤ 2 * Nat.card L * width V := by
  let f (i) (x) := -log ((p i).weight x) - (p i).ent
  calc
    _ ≤ (Law.pi p).avg (fun x => (∑ i, f i (x i)) ^ 2) := by
      refine (Law.sq_avg_le ..).trans_eq ?_
      rw [← hp, Law.avg_map]
      refine Law.avg_congr fun v hv => ?_
      have h := Law.mem_map _ z hv
      rw [hp, Law.mem_supp_pi] at h
      rw [sq_abs, info, shannon, Law.H, hp, Law.weight_pi, Law.ent_pi,
        log_prod (fun i _ => Law.mem_supp.mp (h i)),
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    _ ≤ 2 * Nat.card L * log (Law.pi p).supp.card := by
      have nz (i) : ((p i).supp.card : ℝ) ≠ 0 :=
        ne_of_gt (by exact_mod_cast Finset.card_pos.mpr (p i).nonempty)
      have center (i) : (p i).avg (f i) = 0 := by
        unfold f
        rw [Law.avg_sub, Law.avg_const, ← Law.ent, sub_self]
      rw [pi_second p f center, Law.supp_pi, Fintype.card_piFinset, Nat.cast_prod,
        log_prod (fun i _ => nz i), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => single _
    _ ≤ _ := by
      classical
      let := Fintype.ofFinite V
      rw [← hp, width, Nat.card_eq_fintype_card (α := V)]
      apply mul_le_mul_of_nonneg_left
      · apply log_le_log (by exact_mod_cast Finset.card_pos.mpr (Law.nonempty _))
        apply Nat.cast_le.mpr
        refine (Finset.card_le_card (t := Finset.univ.image z) ?_).trans
          (Finset.card_image_le.trans_eq (Finset.card_univ))
        intro x hx
        obtain ⟨v, -, rfl⟩ := Law.mem_supp_map.mp hx
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      positivity

end Variance

variable {F : ThermalInput} {X : Safe F.b.arch}

lemma rate (w : X.Warm) :
    Tendsto (fun i => width (X i) / F.B i) F.b.U (𝓝 X.rate) := by
  refine w.hasRate.congr fun i => ?_
  rw [F.step, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), width,
    Nat.card_eq_fintype_card, mul_comm, ← div_eq_mul_inv]
  rfl

abbrev scale (F : ThermalInput) : Scale F.ι where
  length := F.B
  base := F.b.U
  large := by
    -- as HodgeBounds Lift Refund schedule_top
    have h : Tendsto (fun i => 2^0 * F.B i) F.b.U atTop := (F.sites 0).large
    simpa using h

lemma slow (F : ThermalInput) (c : ℝ) :
    Tendsto (fun i => c / F.B i) F.b.U (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat c).comp (scale F).large

variable [Digit] [∀ i, Alphabet (X i)]

private lemma limits (w : X.Warm) {A} (s : Stat X A) :
    Tendsto (fun i => shannon (s i) / F.B i) F.b.U (𝓝 (heat s)) := by
  apply tendsto_nhds_limUnder
  have h : Set.Icc 0 (X.rate + 1) ∈ F.b.U.map (fun i => shannon (s i) / F.B i) := by
    refine ((rate w).eventually (ge_mem_nhds (lt_add_one _))).mono
      fun i hi => ⟨div_nonneg (shannon_nonneg _) (Nat.cast_nonneg _), ?_⟩
    exact (div_le_div_of_nonneg_right (shannon_le_width _) (Nat.cast_nonneg _)).trans hi
  obtain ⟨x,-,k⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr h)
  exact ⟨x,k⟩

lemma quantities (w : X.Warm) : EntropyLimits X where
  limits s := ⟨limits w s,
    ge_of_tendsto' (limits w s) (fun _ => div_nonneg (shannon_nonneg _) (Nat.cast_nonneg _)),
    le_of_tendsto_of_tendsto' (limits w s) (rate w) (fun _ =>
      div_le_div_of_nonneg_right (shannon_le_width _) (Nat.cast_nonneg _))⟩
  conditional s f h := by
    have k := (limits w f).sub (limits w s)
    suffices t : Tendsto (fun i => (unif _).CE (f i) (s i) / F.B i)
        F.b.U (𝓝 (heat f - heat s)) from
      ⟨t, ge_of_tendsto' t fun _ => div_nonneg (Law.CE_nonneg ..) (Nat.cast_nonneg _)⟩
    refine k.congr fun i => ?_
    have e : shannon (f i) = shannon (f i ⊔ᵣ s i) :=
      shannon_eq (.pair (.refl _) (h i)) .fst
    rw [e, ← sub_div, shannon, shannon, Law.H_pair, add_sub_cancel_right]
  dust s h := by
    have k := (limits w s).add (limits w s)
    rw [h, zero_add] at k
    refine squeeze_zero (fun _ => div_nonneg (loss_nonneg ..) (Nat.cast_nonneg _)) (fun i => ?_) k
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ (unif _).avg (fun x => info (s i) x + shannon (s i)) := Law.avg_mono _ fun x _ => by
        have a : 0 ≤ info (s i) x := neg_nonneg.mpr (Real.log_nonpos (Law.nonneg ..) (Law.weight_le_one ..))
        exact abs_sub_le_iff.mpr (by constructor <;> linarith [shannon_nonneg (s i)])
      _ = _ := by rw [Law.avg_add, avg_info, Law.avg_const]
  output m L _ z p hp := by
    refine ⟨?_, fun i => by rw [shannon, Law.H, hp, Law.ent_pi], ?_⟩
    · have k := ((slow F (2 * Nat.card L)).mul (rate w)).sqrt
      rw [zero_mul, Real.sqrt_zero] at k
      refine squeeze_zero (fun _ => div_nonneg (loss_nonneg ..) (Nat.cast_nonneg _)) (fun i => ?_) k
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_mul_div_comm, ← pow_two]
      exact div_le_div_of_nonneg_right (second (z i) (p i) (hp i)) (sq_nonneg _)
    intro K k i
    rw [← Law.pi_map, ← hp, Law.map_map]
  diff p := by
    change p.ent - p.H Prod.fst = _
    rw [← Law.H_id, show id = Prod.fst ⊔ᵣ Prod.snd by rfl, Law.H_pair_comm, Law.H_pair]
    ring

lemma coordinates (w : X.Warm) (P : Split X) :
    P.a.Warm ∧ P.b.Warm ∧ (∀ i, Alphabet (P.a i)) ∧ (∀ i, Alphabet (P.b i)) ∧
      P.a.rate + P.b.rate = X.rate := by
  have e (i) : Fintype.card (X i) = Fintype.card (P.a i) * Fintype.card (P.b i) := by
    rw [← Fintype.card_congr (P.merge i), Fintype.card_prod]
  have ha (i) : Fintype.card (P.a i) ∣ Fintype.card (X i) := by rw [e]; exact dvd_mul_right ..
  have hb (i) : Fintype.card (P.b i) ∣ Fintype.card (X i) := by rw [e]; exact dvd_mul_left ..
  have wa := w.of_dvd (Y := P.a) ha
  have wb := w.of_dvd (Y := P.b) hb
  exact ⟨wa,wb,
    fun i => Alphabet.of_dvd (Y := X i) (by simpa only [Nat.card_eq_fintype_card] using ha i),
    fun i => Alphabet.of_dvd (Y := X i) (by simpa only [Nat.card_eq_fintype_card] using hb i),
    ((wa.hasRate.pair wb.hasRate).equiv (Y := X) P.merge).rate.symm⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Powder
