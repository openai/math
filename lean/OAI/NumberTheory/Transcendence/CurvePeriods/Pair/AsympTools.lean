module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympOperations
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympPrice
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Asymptotic comparison tools and bookkeeping

* Working at logarithmic scales
* Diagonal arguments
* Summing price inequalities
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

open Filter Real

variable {C D : Cut} {x y z s t : Fam ℝ}

/-! ## Some general inference lemmas -/

theorem price_via (z : Fam ℝ) (h : x ≪[C] z) (h' : z ≪[C] y) : x ≪[C] y :=
  h.trans h'

theorem saving_via (z : Fam ℝ) (h : x ≪[C] z) (h' : z ≪≪[C] y) : x ≪≪[C] y :=
  h.trans_saving h'

theorem price_of_sub_add (h : x-y ≪[C] z) (h' : y ≪[C] z) : x ≪[C] z := by
  price [h, h', always (sub_add_cancel x y)]

theorem small_sub (h : x-y ≪≪[base] y) : x ≍[base] y := by
  refine ⟨price_of_sub_add h.price (.refl _), ?_⟩
  price [h, always (sub_sub_cancel x y)]

theorem small_sub_pos (h : x-y ≪≪[base] y) (hy : Ev (0 ≤ y)) : Ev (0 < x) := by
  filter_upwards [h.lt, hy] with i hi hi'
  rw [abs_of_nonneg hi', abs_lt] at hi
  linarith

/-! ## Powers and logs -/

theorem Large.exp (hs : Large s) : Large (Real.exp s) :=
  tendsto_exp_atTop.comp hs

theorem Large.gap_exp (hs : Large s) : Gap s (Real.exp s) := by
  simpa only [log_exp] using hs.exp.gap_log

theorem Large.power_le_of_price (hs : Large s) (h : s ≪[C] 1) : power s ≤ C := by
  apply hs.power_le
  simpa only [log_one, sub_zero] using (h (by price [hs])).2

theorem le_subpower_of_saving (h : 1 ≪≪[C] s) : C ≤ subpower s := by
  apply le_subpower
  simpa only [log_one, sub_zero] using h.not_ok (by price)

theorem Large.gap_of_price (hs : Large s) (ht : Large t) (h : s ≪[subpower t] 1) :
    Gap s t :=
  ⟨hs, ht, hs.power_le_of_price h⟩

theorem Large.gap_of_saving (hs : Large s) (ht : Large t) (h : 1 ≪≪[power s] t) :
    Gap s t :=
  ⟨hs, ht, le_subpower_of_saving h⟩

theorem power_logs (hs : Large s) :
    x ≍[power s] 1 ↔ Ev (x ≠ 0) ∧ log x ≪[base] log s := by
  rw [price_base]
  constructor
  · intro h
    have hx : Ev (x ≠ 0) := by price [h]
    obtain ⟨a, ha, ha'⟩ := (h.1 hx).2 hs
    obtain ⟨b, hb, hb'⟩ := (h.2 (by price)).2 hs
    refine ⟨hx, a+b, add_pos ha hb, ?_⟩
    filter_upwards [ha', hb', hs.log.ge 0] with i hi hj hk
    rw [log_one] at hi hj
    rw [abs_of_nonneg hk, abs_le]
    constructor
    · linarith [mul_nonneg ha.le hk]
    · linarith [mul_nonneg hb.le hk]
  · rintro ⟨hx, c, hc, h⟩
    constructor <;> intro _
    · refine ⟨by price, fun _ => ⟨c, hc, ?_⟩⟩
      filter_upwards [h, hs.log.ge 0] with i hi hk
      rw [abs_of_nonneg hk, abs_le] at hi
      simpa using hi.2
    · refine ⟨hx, fun _ => ⟨c, hc, ?_⟩⟩
      filter_upwards [h, hs.log.ge 0] with i hi hk
      rw [abs_of_nonneg hk, abs_le] at hi
      rw [log_one]; linarith

theorem log_price (hs : Large s) (h : x ≍[power s] 1) : log x ≪[base] log s :=
  ((power_logs hs).mp h).2

theorem subpower_logs (hs : Large s) :
    x ≍[subpower s] 1 ↔ Ev (x ≠ 0) ∧ log x ≪≪[base] log s := by
  constructor
  · intro h
    have hx : Ev (x ≠ 0) := by price [h]
    refine ⟨hx, saving_base.mpr fun c hc => ?_⟩
    have he : 0 < 1/(2*c) := by positivity
    filter_upwards [(h.1 hx).2 hs _ he, (h.2 (by price)).2 hs _ he, hs.log.gt 0] with i hi hj hk
    rw [log_one] at hi hj
    have hv : |log x| ≤ 1/(2*c)*log s := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_pos hk]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv hc.le) ?_
    field_simp
    linarith
  · rintro ⟨hx, h⟩
    refine ⟨fun _ => ⟨by price, fun _ ε hε => ?_⟩,
      fun _ => ⟨hx, fun _ ε hε => ?_⟩⟩
    · simp only [log_one, sub_zero]
      price [hs.log, h, hε]
    · simp only [log_one, zero_sub]
      price [hs.log, h, hε]

theorem gap_logs (hs : Large s) (ht : Large t) :
    Gap s t ↔ log s ≪≪[base] log t := by
  constructor
  · intro h
    exact ((subpower_logs ht).mp (by price [h])).2
  · intro h
    exact hs.gap_of_price ht ((subpower_logs ht).mpr ⟨by price [hs], h⟩).1

theorem widen_power (hs : Large s) (h : x ≪[power s] 1) :
    ∃ c : ℝ, 0 < c ∧ x ≪≪[subpower s] s ^ c := by
  obtain ⟨a, ha, h⟩ := (price_power hs).mp h
  exact ⟨a+1, by positivity, by price [hs, h]⟩

theorem widen_power_nat (hs : Large s) (h : x ≪[power s] 1) :
    ∃ n : ℕ, 0 < n ∧ x ≪≪[subpower s] s ^ n := by
  obtain ⟨a, ha, h⟩ := widen_power hs h
  obtain ⟨n, hn⟩ := exists_nat_gt a
  exact ⟨n, Nat.cast_pos.mp (ha.trans hn), by price [hs,h] scale [hn]⟩

theorem saving_room (hs : Large s) (h : x ≪≪[subpower s] y) :
    ∃ c : ℝ, 0 < c ∧ x * s ^ c ≪≪[subpower s] y := by
  obtain ⟨a, ha, ha'⟩ := (saving_subpower hs).mp h
  exact ⟨a/2, half_pos ha, by price [hs,h,ha']⟩

theorem saving_power_lb (hs : Large s) (h : 1 ≪≪[subpower s] x) :
    ∃ c : ℝ, 0 < c ∧ s ^ c ≪≪[subpower s] x := by
  simpa only [one_mul] using saving_room hs h

theorem saving_power_ub (hs : Large s) (h : x ≪≪[subpower s] 1) :
    ∃ c : ℝ, 0 < c ∧ x ≪≪[subpower s] s ^ (-c) := by
  obtain ⟨c,hc,hc'⟩ := saving_room hs h
  exact ⟨c,hc,by price [hs,hc']⟩

theorem pow_amplify (hs : Large s) (hx : x ≪[power s] 1) (hy : 1 ≪≪[subpower s] y) :
    ∃ n : ℕ, 0 < n ∧ x ≪≪[subpower s] y ^ n := by
  obtain ⟨a, ha, ha'⟩ := widen_power hs hx
  obtain ⟨b, hb, hb'⟩ := saving_power_lb hs hy
  obtain ⟨n, hn⟩ := exists_nat_gt (a/b)
  have hn₀ := (div_pos ha hb).trans hn
  refine ⟨n, Nat.cast_pos.mp hn₀, ?_⟩
  price [hs, ha', hb'] scale [(div_lt_iff₀ hb).mp hn, hn₀]

theorem price_by_powers (hs : Large s) (y : Fam ℝ) (hy : y ≪[power s] 1)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≪[subpower s] y) :
    x ≪[subpower s] 1 := by
  by_contra hx
  obtain ⟨n, hn, hn'⟩ := pow_amplify hs hy hx
  exact hn' (h n hn)

/-- If a property holds for all smaller scales (with a superpolynomial gap),
then also for some small fixed power. -/
theorem underspill_power (hs : Large s) {p : Fam (ℝ → Prop)}
    (h : ∀ q : Fam ℝ, Gap q s → Ev (p q)) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (p (s ^ ε)) := by
  by_contra! hf
  have hd (n : ℕ) : Ev (∃ q, ¬p q ∧ (n:ℝ) ≤ q ∧ q ^ n ≤ s) := by
    have hn : 0 < (n:ℝ) + 1 := by positivity
    have hd : Large (s ^ (1/((n:ℝ)+1))) := by
      price [hs] scale [one_div_pos.mpr hn]
    have hu : Ev ((s ^ (1/((n:ℝ)+1))) ^ n ≤ s) := by
      price [hs] scale [hn]
    filter_upwards [hf _ (one_div_pos.mpr hn), hd.ge n, hu] with i hi hj hk
    exact ⟨_,hi,hj,hk⟩
  obtain ⟨m, hm, hm'⟩ := overspill hd
  obtain ⟨q, hq⟩ := ev_exists.mp hm'
  obtain ⟨hfail, hl, hu⟩ := (show Ev (¬p q) ∧ Ev ((m:ℝ) ≤ q) ∧ Ev (q^m ≤ s) from
    by simpa only [ev_and] using hq)
  have hml : Large ↑m := tendsto_natCast_atTop_atTop.comp hm
  have hql : Large q := by price [hml,hl]
  apply ev_not.mp hfail (h q (hql.gap_of_price hs ?_))
  apply price_by_powers hs s (by price [hs])
  intro n _
  apply price_of_nonneg (by price [hql])
  filter_upwards [hu, hql.ge 1, hm.eventually (eventually_ge_atTop n)] with i hi hj hk
  exact (pow_le_pow_right₀ hj hk).trans hi

variable {α : Type*}

open scoped Topology

theorem vanishing_exponent (hs : Large s) (h : x ≪≪[base] 1) :
    s ^ x ≍[subpower s] 1 := by
  refine (subpower_logs hs).mpr ⟨by price [hs], ?_⟩
  have hl : Ev (log (s^x) = x * log s) := (hs.gt 0).mono fun _ hi => log_rpow hi _
  price [hs.log, h, hl]

/-- From subpower savings along sequences, obtain a genuine power saving. -/
theorem saving_of_sequences {l : Filter α} [l.IsCountablyGenerated] {S f : α → ℝ}
    (hs : Tendsto S l atTop)
    (h : ∀ a : Fam α, Tendsto (@a) steps l → f a ≪≪[subpower (S a)] 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in l, |f a| ≤ S a ^ (-ε) := by
  have ha : ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ l, |f p.2| ≤ S p.2 ^ (-p.1) := by
    apply eventually_of_sequences
    intro p hp
    have he : p.1 ≪≪[base] 1 := saving_one_iff.mpr (hp.fst.mono_right nhdsWithin_le_nhds)
    have hh : Large (S p.2) := hs.comp hp.snd
    have he' : -p.1 ≪≪[base] 1 := by price [he]
    price [hh, vanishing_exponent hh he', h p.2 hp.snd]
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hpos.and ha.curry).exists

/-! ## Rounding -/

theorem cast_le {m n : Fam ℕ} (h : Ev (m ≤ n)) : Ev ((m:ℝ) ≤ n) :=
  h.mono fun _ hi => Nat.cast_le.mpr hi

theorem cast_one_le {n : Fam ℕ} (h : Ev (n ≠ 0)) : Ev (1 ≤ (n:ℝ)) :=
  h.mono fun _ hi => Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi)

theorem cast_price {n : Fam ℕ} (h : Ev ((n:ℝ) ≠ 0)) : 1 ≪[base] ↑n := by
  price [cast_one_le (h.mono fun _ hi => Nat.cast_ne_zero.mp hi)]

theorem comparable_ceil (h : Ev (1 ≤ x)) : ↑⌈x⌉₊ ≍[base] x := by
  have hu : Ev ((⌈x⌉₊:ℝ) < x+1) :=
    h.mono fun _ hi => Nat.ceil_lt_add_one (zero_le_one.trans hi)
  price [h, hu, always (Nat.le_ceil x)]

theorem comparable_floor (h : Ev (1 ≤ x)) : ↑⌊x⌋₊ ≍[base] x := by
  have hl : Ev (⌊x⌋₊ ≠ 0) := h.mono fun _ hi => (Nat.floor_pos.mpr hi).ne'
  have hu : Ev ((⌊x⌋₊:ℝ) ≤ x) :=
    h.mono fun _ hi => Nat.floor_le (zero_le_one.trans hi)
  price [h, cast_one_le hl, hu, always (Nat.lt_floor_add_one x)]

/-! ## Sums -/

open Finset
open scoped BigOperators

variable {u : Fam (Finset α)} {f g : Fam (α → ℝ)}

/-- Charge a large sum to an individual summand, paying at most
the proportional amount of an auxiliary budget. -/
theorem saturate_sum (h : Ev (∑ i ∈ u, f i ≠ 0)) (nn : Ev (∀ i ∈ u, 0 ≤ g i)) :
    ∃ i : Fam α, Ev (i ∈ u) ∧ Ev (f i ≠ 0) ∧
      (∑ j ∈ u, f j) * g i ≪[base] f i * (∑ j ∈ u, g j) := by
  have claim : Ev (∃ i ∈ u, f i ≠ 0 ∧
      |∑ j ∈ u, f j| * g i ≤ |f i| * (∑ j ∈ u, g j)) := by
    filter_upwards [h,nn] with k hk hk'
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hk
    by_contra! hn
    apply not_lt_of_ge (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs f u) (sum_nonneg hk'))
    rw [sum_mul, mul_sum]
    refine sum_lt_sum ?_ ⟨i,hi,hn i hi hi'⟩
    intro j hj
    by_cases he : f j = 0
    · rw [he, abs_zero, zero_mul]
      exact mul_nonneg (abs_nonneg _) (hk' j hj)
    · exact (hn j hj he).le
  obtain ⟨i,hi⟩ := ev_exists.mp claim
  rw [ev_and, ev_and] at hi
  refine ⟨i,hi.1,hi.2.1,?_⟩
  have hnn : Ev (0 ≤ g i) := (nn.and hi.1).mono fun _ h => h.1 _ h.2
  price [hnn, hi.2.2]

theorem price_sum (nn : Ev (∀ i ∈ u, 0 ≤ g i))
    (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] g i) :
    ∑ i ∈ u, f i ≪[C] ∑ i ∈ u, g i :=
  Price.sum_variable h nn

theorem price_sum_via (g : Fam (α → ℝ)) (nn : Ev (∀ i ∈ u, 0 ≤ g i))
    (cost : ∑ i ∈ u, g i ≪[C] x)
    (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] g i) :
    ∑ i ∈ u, f i ≪[C] x :=
  (price_sum nn h).trans cost

theorem saving_sum (g : Fam (α → ℝ)) (nn : Ev (∀ i ∈ u, 0 ≤ g i))
    (nz : Ev (x ≠ 0)) (cost : ∑ i ∈ u, g i ≪[C] x)
    (h : ∀ i : Fam α, Ev (i ∈ u) → Ev (f i ≠ 0) → f i ≪≪[C] g i) :
    ∑ i ∈ u, f i ≪≪[C] x := by
  by_contra hf
  have hn : Ev (∑ i ∈ u, f i ≠ 0) := by price [hf,nz]
  obtain ⟨i,hi,hi',sat⟩ := saturate_sum hn nn
  price [hf, nz, hi', cost, sat, h i hi hi']

theorem price_sum_const (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] x) :
    ∑ i ∈ u, f i ≪[C] #u * x :=
  Price.sum_card h

theorem price_sum_unit (x : Fam ℝ) (cost : #u * x ≪[C] y)
    (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] x) :
    ∑ i ∈ u, f i ≪[C] y :=
  (price_sum_const h).trans cost

theorem saving_sum_unit (x : Fam ℝ) (nz : Ev (y ≠ 0)) (cost : #u * x ≪[C] y)
    (h : ∀ i : Fam α, Ev (i ∈ u) → Ev (f i ≠ 0) → f i ≪≪[C] x) :
    ∑ i ∈ u, f i ≪≪[C] y := by
  apply saving_sum (fun _ => |x|) (always fun _ _ => abs_nonneg _) nz
  · simp only [sum_const, nsmul_eq_mul]
    price [cost]
  · intro i hi hi'
    price [h i hi hi']

theorem price_expect (nn : Ev (∀ i ∈ u, 0 ≤ g i))
    (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] g i) :
    𝔼 i ∈ u, f i ≪[C] 𝔼 i ∈ u, g i := by
  simp only [expect_eq_sum_div_card]
  price [price_sum nn h]

theorem price_expect_const (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] x) :
    𝔼 i ∈ u, f i ≪[C] x := by
  simp only [expect_eq_sum_div_card]
  price [price_sum_const h]

theorem price_expect_via (g : Fam (α → ℝ)) (nn : Ev (∀ i ∈ u, 0 ≤ g i))
    (cost : 𝔼 i ∈ u, g i ≪[C] x)
    (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪[C] g i) :
    𝔼 i ∈ u, f i ≪[C] x :=
  (price_expect nn h).trans cost

theorem saving_expect (g : Fam (α → ℝ)) (nn : Ev (∀ i ∈ u, 0 ≤ g i))
    (nz : Ev (x ≠ 0)) (cost : 𝔼 i ∈ u, g i ≪[C] x)
    (h : ∀ i : Fam α, Ev (i ∈ u) → Ev (f i ≠ 0) → f i ≪≪[C] g i) :
    𝔼 i ∈ u, f i ≪≪[C] x := by
  simp only [expect_eq_sum_div_card] at cost ⊢
  by_contra hf
  have hn : Ev (∑ i ∈ u, f i ≠ 0) := by price [hf,nz]
  obtain ⟨i,hi,hi',sat⟩ := saturate_sum hn nn
  price [hf, nz, hi', cost, sat, h i hi hi']

theorem saving_expect_const (nz : Ev (x ≠ 0))
    (h : ∀ i : Fam α, Ev (i ∈ u) → f i ≪≪[C] x) :
    𝔼 i ∈ u, f i ≪≪[C] x := by
  apply saving_expect (fun _ => |x|) (always fun _ _ => abs_nonneg _) nz
  · exact price_expect_const fun _ _ => by price
  · intro i hi _
    price [h i hi]

/-! ## Fixed finite sets -/

variable {v : Finset α}

theorem price_prod_pow (h : ∀ i ∈ v, f i ≪[C] x) :
    ∏ i ∈ v, f i ≪[C] x^#v := by
  simpa only [prod_const] using Price.prod (g := fun _ => x) h

theorem comparable_prod_pow (h : ∀ i ∈ v, f i ≍[C] x) :
    ∏ i ∈ v, f i ≍[C] x^#v := by
  simpa only [prod_const] using Comparable.prod (g := fun _ => x) h

theorem saving_sub_prod (w : Fam (α → ℝ))
    (h₁ : ∀ i ∈ v, g i ≪[C] w i)
    (h₂ : ∀ i ∈ v, f i - g i ≪≪[C] w i) :
    (∏ i ∈ v, f i) - (∏ i ∈ v, g i) ≪≪[C] ∏ i ∈ v, w i := by
  classical
  induction v using Finset.induction_on with
  | empty => simp only [prod_empty, sub_self]; price
  | @insert i v hi ih =>
    have h₁' : ∀ j ∈ v, g j ≪[C] w j := fun j hj => h₁ j (mem_insert_of_mem hj)
    specialize ih h₁' (fun j hj => h₂ j (mem_insert_of_mem hj))
    specialize h₁ i (mem_insert_self ..)
    specialize h₂ i (mem_insert_self ..)
    simp only [prod_insert hi]
    have rule (a b c d : ℝ) : a*b - c*d = a*(b-d) + (a-c)*d := by ring
    simp only [rule]
    price [Price.prod h₁', ih, h₂, price_of_sub_add h₂.price h₁]

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
