module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale

/-!
# Power bounds along an ultrafilter

Estimates in powers of a growth scale are stable under algebraic operations
and reindexing. Upper and lower bounds can be combined to compare products,
quotients and finite sums.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
open Filter Topology Asymptotics OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {I : Type} (C : GrowthScale I)

/-- Lower bound. Eventually positive! -/
def PowerLowerBound (f : I → ℝ) (d : ℝ) : Prop :=
  ∀ e : ℝ, e < d → ∀ᶠ i in C.U, C.k i ^ e ≤ f i

/-- Matching upper and lower bounds on the power-growth exponent. -/
structure HasPowerOrder (f : I → ℝ) (d : ℝ) : Prop where
  rate : C.Rate f d
  hi : C.PowerLowerBound f d

variable {A B : Type*} {f g : I → ℝ} {d e : ℝ}

lemma kpow_pos (i : I) (d : ℝ) : 0 < C.k i ^ d :=
  Real.rpow_pos_of_pos (C.k_pos i) _

lemma kpow_mono (i : I) (h : d ≤ e) : C.k i ^ d ≤ C.k i ^ e :=
  Real.rpow_le_rpow_of_exponent_le (C.one_lt_k i).le h

lemma kpow_lt (i : I) (h : d < e) : C.k i ^ d < C.k i ^ e :=
  Real.rpow_lt_rpow_of_exponent_lt (C.one_lt_k i) h

lemma kpow_grows (h : 0 < d) : Tendsto (fun i ↦ C.k i ^ d) C.U atTop :=
  (tendsto_rpow_atTop h).comp C.grows

lemma kpow_decay (h : d < 0) : Tendsto (fun i ↦ C.k i ^ d) C.U (𝓝 0) := by
  have hy := tendsto_rpow_neg_atTop (neg_pos.mpr h)
  simp only [neg_neg] at hy
  exact hy.comp C.grows

variable {C}

/-! ## Basic upper bounds -/

section
variable [Norm A] [Norm B] {x x' : I → A} {y : I → B}

lemma Rate.norm_lt (h : C.Rate x d) (he : d < e) :
    ∀ᶠ i in C.U, ‖x i‖ < C.k i ^ e := by
  obtain ⟨_,ha,hb⟩ := exists_between he
  exact (h _ ha).mono fun i hi ↦ hi.trans_lt (C.kpow_lt i hb)

lemma Rate.le (h : C.Rate f d) (he : d < e) :
    ∀ᶠ i in C.U, f i ≤ C.k i ^ e :=
  (h e he).mono fun _ hi ↦ (le_abs_self _).trans hi

lemma Rate.lt (h : C.Rate f d) (he : d < e) :
    ∀ᶠ i in C.U, f i < C.k i ^ e :=
  (h.norm_lt he).mono fun _ hi ↦ (le_abs_self _).trans_lt hi

lemma Rate.of_norm_le (h : C.Rate x d) (h' : ∀ᶠ i in C.U, ‖y i‖ ≤ ‖x i‖) : C.Rate y d :=
  fun _ he ↦ ((h _ he).and h').mono fun _ ht ↦ ht.2.trans ht.1

lemma Rate.congr (h : C.Rate x d) (h' : x =ᶠ[↑C.U] x') : C.Rate x' d :=
  h.of_norm_le (h'.mono fun _ hi ↦ by rw [hi])

lemma Rate.of_bound (h : C.Rate f d) (h' : ∀ᶠ i in C.U, ‖y i‖ ≤ f i) : C.Rate y d :=
  h.of_norm_le (h'.mono fun _ hi ↦ hi.trans (le_abs_self _))

lemma Rate.of_le (h : C.Rate f d) (h' : ∀ᶠ i in C.U, 0 ≤ g i ∧ g i ≤ f i) : C.Rate g d :=
  h.of_bound (h'.mono fun _ hi ↦ (Real.norm_of_nonneg hi.1).le.trans hi.2)

lemma rate_of_le (h : ∀ᶠ i in C.U, 0 ≤ f i ∧ f i ≤ C.k i ^ d) : C.Rate f d :=
  rate_of (h.mono fun _ hi ↦ (Real.norm_of_nonneg hi.1).le.trans hi.2)

variable (C)

lemma kpow_rate (d : ℝ) : C.Rate (fun i ↦ C.k i ^ d) d :=
  rate_of_le (.of_forall fun i ↦ ⟨(C.kpow_pos i d).le, le_rfl⟩)

lemma sub_of_bounded (b : ℝ) (h : ∀ᶠ i in C.U, ‖x i‖ ≤ b) : C.Sub x :=
  (C.sub_iff _).2 (C.ramp.log.sub_of_bounded b h)

lemma sub_const (a : A) : C.Sub (fun _ ↦ a) :=
  (C.sub_iff _).2 (C.ramp.log.sub_const a)

lemma rate_const (a : A) (hd : 0 ≤ d) : C.Rate (fun _ ↦ a) d :=
  (C.sub_const a).mono hd

lemma lk_sub : C.Sub C.lk := by
  intro d hd
  refine (((isLittleO_log_rpow_atTop hd).comp_tendsto C.grows).bound one_pos).mono fun i hi ↦ ?_
  simpa only [lk, Function.comp_apply, Real.norm_of_nonneg (C.kpow_pos i d).le, one_mul] using hi

end

section
variable [SeminormedAddCommGroup A] {x y : I → A}

lemma sub_of_tendsto {a : A} (h : Tendsto x C.U (𝓝 a)) : C.Sub x :=
  h.norm.isBoundedUnder_le.elim fun b hb ↦ C.sub_of_bounded b hb

lemma Rate.tendsto_zero (h : C.Rate x d) (hd : d < 0) :
    Tendsto x C.U (𝓝 0) := by
  obtain ⟨_,ha,hb⟩ := exists_between hd
  exact squeeze_zero_norm' (h _ ha) (C.kpow_decay hb)

lemma rate_zero (C : GrowthScale I) (d : ℝ) : C.Rate (fun _ ↦ (0 : A)) d :=
  rate_of (.of_forall fun i ↦ (norm_zero).le.trans (C.kpow_pos i d).le)

lemma Rate.norm (h : C.Rate x d) : C.Rate (fun i ↦ ‖x i‖) d :=
  h.of_norm_le (.of_forall fun _ ↦ (norm_norm _).le)

lemma Rate.abs (h : C.Rate f d) : C.Rate (fun i ↦ |f i|) d := h.norm

lemma Rate.neg (h : C.Rate x d) : C.Rate (fun i ↦ -x i) d :=
  h.of_norm_le (.of_forall fun _ ↦ (norm_neg _).le)

lemma Rate.add (h : C.Rate x d) (g : C.Rate y d) : C.Rate (fun i ↦ x i + y i) d := by
  rw [rate_iff] at *
  intro _ he
  obtain ⟨_,ha,hb⟩ := exists_between he
  exact (h _ ha).add (g _ ha) hb

lemma Rate.sub (h : C.Rate x d) (g : C.Rate y d) : C.Rate (fun i ↦ x i - y i) d := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma Rate.add_max (h : C.Rate x d) (g : C.Rate y e) :
    C.Rate (fun i ↦ x i + y i) (max d e) :=
  (h.mono (le_max_left ..)).add (g.mono (le_max_right ..))

lemma Rate.add_const (h : C.Rate x d) (a : A) (hd : 0 ≤ d) :
    C.Rate (fun i ↦ x i + a) d :=
  h.add (C.rate_const _ hd)

lemma rate_sum {J : Type*} {s : Finset J} {x : I → J → A}
    (h : ∀ j ∈ s, C.Rate (fun i ↦ x i j) d) : C.Rate (fun i ↦ ∑ j ∈ s, x i j) d := by
  induction s using Finset.cons_induction with
  | empty => simpa using C.rate_zero (A := A) d
  | cons j s hj ih =>
    simp only [Finset.sum_cons]
    exact (h j (by simp)).add (ih fun _ ha ↦ h _ (by simp [ha]))

end

lemma Rate.max (hf : C.Rate f d) (hg : C.Rate g d) :
    C.Rate (fun i ↦ max (f i) (g i)) d := by
  intro _ he
  filter_upwards [hf _ he, hg _ he] with i hi hj
  rcases max_choice (f i) (g i) with he|he <;> rwa [he]

lemma Rate.min (hf : C.Rate f d) (hg : C.Rate g d) :
    C.Rate (fun i ↦ min (f i) (g i)) d := by
  intro _ he
  filter_upwards [hf _ he, hg _ he] with i hi hj
  rcases min_choice (f i) (g i) with he|he <;> rwa [he]

lemma rate_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty) {f : I → J → ℝ}
    (h : ∀ j ∈ s, C.Rate (fun i ↦ f i j) d) :
    C.Rate (fun i ↦ s.sup' hs (f i)) d := by
  intro e he
  have : ∀ᶠ i in C.U, ∀ j ∈ s, ‖f i j‖ ≤ C.k i ^ e :=
    (eventually_all_finset _).mpr fun _ hj ↦ h _ hj _ he
  filter_upwards [this] with i hi
  obtain ⟨j,hj,eq⟩ := s.exists_mem_eq_sup' hs (f i)
  rw [eq]
  exact hi _ hj

lemma rate_pi {J : Type*} [Fintype J] {A : J → Type*} [∀ j, SeminormedAddGroup (A j)]
    {x : I → ∀ j, A j} (h : ∀ j, C.Rate (fun i ↦ x i j) d) : C.Rate x d := by
  intro e he
  simp_rw [pi_norm_le_iff_of_nonneg (C.kpow_pos _ _).le]
  exact eventually_all.mpr fun _ ↦ h _ _ he

section
variable [SeminormedRing A] {x y : I → A}

lemma Rate.mul (h : C.Rate x d) (g : C.Rate y e) :
    C.Rate (fun i ↦ x i * y i) (d + e) := by
  rw [rate_iff] at h g ⊢
  intro c hc
  obtain ⟨d',ha,hb⟩ := exists_between (show d < c - e by linarith)
  have t := (h _ ha).mul (g (c-d') (by linarith))
  rw [add_sub_cancel] at t
  exact t

lemma Rate.mul_sub (h : C.Rate x d) (g : C.Sub y) :
    C.Rate (fun i ↦ x i * y i) d := by
  simpa only [add_zero] using h.mul g

lemma Rate.sub_mul (h : C.Sub x) (g : C.Rate y e) :
    C.Rate (fun i ↦ x i * y i) e := by
  simpa only [zero_add] using h.mul g

lemma Rate.mul_const (h : C.Rate x d) (b : A) : C.Rate (fun i ↦ x i * b) d :=
  h.mul_sub (C.sub_const b)

lemma Rate.const_mul (h : C.Rate x d) (b : A) : C.Rate (fun i ↦ b * x i) d :=
  (C.sub_const b).sub_mul h

lemma Rate.pow (h : C.Rate x d) (n : ℕ) : C.Rate (fun i ↦ x i ^ n) (d * n) := by
  induction n with
  | zero => simpa using C.sub_const (1 : A)
  | succ n ih =>
    simp only [pow_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact ih.mul h

lemma Rate.pow_sub (h : C.Sub x) (n : ℕ) : C.Sub (fun i ↦ x i ^ n) := by
  simpa only [zero_mul] using h.pow n

end

lemma Rate.div_const [NormedField A] {x : I → A} (h : C.Rate x d) (b : A) :
    C.Rate (fun i ↦ x i / b) d := by
  simp only [div_eq_mul_inv]
  exact h.mul_const _

lemma Rate.rpow (h : C.Rate f d) (hf : ∀ᶠ i in C.U, 0 ≤ f i) (he : 0 ≤ e) :
    C.Rate (fun i ↦ f i ^ e) (d * e) := by
  rcases he.eq_or_lt with rfl | he
  · simpa using C.sub_const (1 : ℝ)
  intro a ha
  filter_upwards [hf,h.le ((lt_div_iff₀ he).mpr ha)] with i hi hj
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hi _)]
  refine (Real.rpow_le_rpow hi hj he.le).trans ?_
  rw [← Real.rpow_mul (C.k_pos i).le, div_mul_cancel₀ _ he.ne']

lemma Rate.floor (h : C.Rate f d) : C.Rate (fun i ↦ (⌊f i⌋₊ : ℝ)) d :=
  h.abs.of_bound (.of_forall fun i ↦ by
    rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (Nat.floor_mono (le_abs_self _))).trans
      (Nat.floor_le (abs_nonneg _)))

lemma Rate.ceil (h : C.Rate f d) (hd : 0 ≤ d) : C.Rate (fun i ↦ (⌈f i⌉₊ : ℝ)) d :=
  (h.abs.add_const 1 hd).of_bound (.of_forall fun i ↦ by
    rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans
      (Nat.ceil_lt_add_one (abs_nonneg _)).le)

lemma rate_int {z : I → ℤ} :
    C.Rate z d ↔ C.Rate (fun i ↦ (z i : ℝ)) d := by
  simp only [Rate, Int.norm_cast_real]

lemma Rate.intCast {z : I → ℤ} (h : C.Rate z d) : C.Rate (fun i ↦ (z i : ℝ)) d :=
  rate_int.mp h

/-! ## Lower bounds, two-sided bounds -/

lemma powerLowerBound_of (h : ∀ᶠ i in C.U, C.k i ^ d ≤ f i) : C.PowerLowerBound f d :=
  fun _ he ↦ h.mono fun i hi ↦ (C.kpow_mono i he.le).trans hi

lemma PowerLowerBound.mono (h : C.PowerLowerBound f d) (he : e ≤ d) : C.PowerLowerBound f e :=
  fun _ ha ↦ h _ (ha.trans_le he)

lemma PowerLowerBound.of_le (h : C.PowerLowerBound f d) (he : f ≤ᶠ[↑C.U] g) : C.PowerLowerBound g d :=
  fun _ ha ↦ ((h _ ha).and he).mono fun _ t ↦ t.1.trans t.2

lemma PowerLowerBound.congr (h : C.PowerLowerBound f d) (he : f =ᶠ[↑C.U] g) : C.PowerLowerBound g d :=
  h.of_le he.le

lemma HasPowerOrder.congr (h : C.HasPowerOrder f d) (he : f =ᶠ[↑C.U] g) : C.HasPowerOrder g d :=
  ⟨h.rate.congr he,h.hi.congr he⟩

lemma PowerLowerBound.gt (h : C.PowerLowerBound f d) (he : e < d) : ∀ᶠ i in C.U, C.k i ^ e < f i := by
  obtain ⟨_,ha,hb⟩ := exists_between he
  exact (h _ hb).mono fun i hi ↦ (C.kpow_lt i ha).trans_le hi

lemma PowerLowerBound.pos (h : C.PowerLowerBound f d) : ∀ᶠ i in C.U, 0 < f i :=
  (h _ (sub_one_lt d)).mono fun i hi ↦ (C.kpow_pos i _).trans_le hi

lemma HasPowerOrder.pos (h : C.HasPowerOrder f d) : ∀ᶠ i in C.U, 0 < f i := h.hi.pos

lemma PowerLowerBound.grows (h : C.PowerLowerBound f d) (hd : 0 < d) : Tendsto f C.U atTop :=
  tendsto_atTop_mono' _ (h _ (half_lt_self hd)) (C.kpow_grows (half_pos hd))

lemma HasPowerOrder.grows (h : C.HasPowerOrder f d) (hd : 0 < d) : Tendsto f C.U atTop := h.hi.grows hd

lemma rpow_powerLowerBound (C : GrowthScale I) (d : ℝ) : C.PowerLowerBound (fun i ↦ C.k i ^ d) d :=
  powerLowerBound_of (.of_forall fun _ ↦ le_rfl)

lemma rpow_hasPowerOrder (C : GrowthScale I) (d : ℝ) : C.HasPowerOrder (fun i ↦ C.k i ^ d) d :=
  ⟨C.kpow_rate d,C.rpow_powerLowerBound d⟩

lemma height_hasPowerOrder (C : GrowthScale I) : C.HasPowerOrder C.k 1 := by simpa using C.rpow_hasPowerOrder 1

lemma powerLowerBound_of_ge {c : ℝ} (hc : 0 < c) (h : ∀ᶠ i in C.U, c ≤ f i) : C.PowerLowerBound f 0 :=
  fun _ he ↦ (((C.kpow_decay he).eventually (ge_mem_nhds hc)).and h).mono fun _ t ↦ t.1.trans t.2

lemma hasPowerOrder_const (C : GrowthScale I) {c : ℝ} (hc : 0 < c) : C.HasPowerOrder (fun _ ↦ c) 0 :=
  ⟨C.sub_const c, powerLowerBound_of_ge hc (.of_forall fun _ ↦ le_rfl)⟩

lemma powerLowerBound_of_tendsto (h : Tendsto f C.U atTop) : C.PowerLowerBound f 0 :=
  powerLowerBound_of_ge one_pos (h.eventually (eventually_ge_atTop _))

lemma logHeight_hasPowerOrder (C : GrowthScale I) : C.HasPowerOrder C.lk 0 := ⟨C.lk_sub, powerLowerBound_of_tendsto C.lk_grows⟩

lemma hasPowerOrder_of_tendsto {c : ℝ} (h : Tendsto f C.U (𝓝 c)) (hc : 0 < c) : C.HasPowerOrder f 0 :=
  ⟨sub_of_tendsto h,powerLowerBound_of_ge (half_pos hc) (h.eventually (le_mem_nhds (half_lt_self hc)))⟩

lemma Rate.vs (h : C.Rate f d) (j : C.PowerLowerBound g e) (he : d < e) : ∀ᶠ i in C.U, f i < g i := by
  obtain ⟨_,ha,hb⟩ := exists_between he
  filter_upwards [h.lt ha,j _ hb] with _ hi hj
  exact hi.trans_le hj

lemma Rate.isLittleO [SeminormedAddCommGroup A] {x : I → A} (h : C.Rate x d)
    (j : C.PowerLowerBound g e) (he : d < e) : x =o[↑C.U] g := by
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [(h.norm.div_const c).vs j he] with _ hi
  exact (div_le_iff₀' hc).mp (hi.le.trans (le_abs_self _))

lemma Rate.vs_le (h : C.Rate f d) (j : C.PowerLowerBound f e) : e ≤ d :=
  le_of_not_gt fun he ↦ let ⟨_,hi⟩ := (h.vs j he).exists; lt_irrefl _ hi

lemma HasPowerOrder.unique (h : C.HasPowerOrder f d) (j : C.HasPowerOrder f e) : d = e :=
  (j.rate.vs_le h.hi).antisymm (h.rate.vs_le j.hi)

lemma HasPowerOrder.add (h : C.HasPowerOrder f d) (j : C.HasPowerOrder g e) :
    C.HasPowerOrder (fun i ↦ f i + g i) (max d e) := by
  refine ⟨h.rate.add_max j.rate,?_⟩
  rcases max_choice d e with hh|hh <;> rw [hh]
  · exact h.hi.of_le (j.pos.mono fun _ hi ↦ le_add_of_nonneg_right hi.le)
  · exact j.hi.of_le (h.pos.mono fun _ hi ↦ le_add_of_nonneg_left hi.le)

lemma powerLowerBound_iff_inv : C.PowerLowerBound f d ↔ (∀ᶠ i in C.U, 0 < f i) ∧ C.Rate (fun i ↦ (f i)⁻¹) (-d) := by
  refine ⟨fun h ↦ ⟨h.pos, ?_⟩, ?_⟩
  · intro e he
    filter_upwards [h.pos,h (-e) (by linarith)] with i hi hj
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hi.le)]
    rwa [inv_le_comm₀ hi (C.kpow_pos i _), ← Real.rpow_neg (C.k_pos i).le]
  · rintro ⟨h,j⟩ e he
    filter_upwards [h,j.le (neg_lt_neg he)] with i hi hj
    rwa [Real.rpow_neg (C.k_pos i).le, inv_le_inv₀ hi (C.kpow_pos i _)] at hj

lemma PowerLowerBound.inv (h : C.PowerLowerBound f d) : C.Rate (fun i ↦ (f i)⁻¹) (-d) :=
  (powerLowerBound_iff_inv.mp h).2

lemma Rate.inv (h : C.Rate f d) (j : ∀ᶠ i in C.U, 0 < f i) : C.PowerLowerBound (fun i ↦ (f i)⁻¹) (-d) :=
  powerLowerBound_iff_inv.mpr ⟨j.mono fun _ ↦ inv_pos.mpr, by simpa⟩

lemma HasPowerOrder.inv (h : C.HasPowerOrder f d) : C.HasPowerOrder (fun i ↦ (f i)⁻¹) (-d) :=
  ⟨h.hi.inv,h.rate.inv h.pos⟩

lemma PowerLowerBound.mul (h : C.PowerLowerBound f d) (j : C.PowerLowerBound g e) : C.PowerLowerBound (fun i ↦ f i * g i) (d+e) := by
  refine powerLowerBound_iff_inv.mpr ⟨(h.pos.and j.pos).mono fun _ t ↦ mul_pos t.1 t.2,?_⟩
  simp only [mul_inv, neg_add]
  exact h.inv.mul j.inv

lemma HasPowerOrder.mul (h : C.HasPowerOrder f d) (j : C.HasPowerOrder g e) :
    C.HasPowerOrder (fun i ↦ f i * g i) (d+e) :=
  ⟨h.rate.mul j.rate,h.hi.mul j.hi⟩

lemma Rate.div (h : C.Rate f d) (j : C.PowerLowerBound g e) : C.Rate (fun i ↦ f i / g i) (d-e) := by
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using h.mul j.inv

lemma HasPowerOrder.div (h : C.HasPowerOrder f d) (j : C.HasPowerOrder g e) :
    C.HasPowerOrder (fun i ↦ f i / g i) (d-e) := by
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using h.mul j.inv

lemma PowerLowerBound.div_const (h : C.PowerLowerBound f d) {a : ℝ} (ha : 0 < a) :
    C.PowerLowerBound (fun i ↦ f i / a) d := by
  simpa only [div_eq_mul_inv, add_zero] using h.mul (C.hasPowerOrder_const (inv_pos.mpr ha)).hi

lemma HasPowerOrder.add_rate (h : C.HasPowerOrder f d) (j : C.Rate g e) (he : e < d) :
    C.HasPowerOrder (fun i ↦ f i + g i) d := by
  have t := h.hi.div_const zero_lt_two
  refine ⟨h.rate.add (j.mono he.le),t.of_le ((j.neg.vs t he).mono fun i hi ↦ ?_)⟩
  show f i / 2 ≤ f i + g i
  linarith

lemma PowerLowerBound.rpow (h : C.PowerLowerBound f d) (he : 0 ≤ e) : C.PowerLowerBound (fun i ↦ f i ^ e) (d*e) := by
  rcases he.eq_or_lt with rfl|he
  · simpa using (C.hasPowerOrder_const one_pos).hi
  intro a ha
  filter_upwards [h _ ((div_lt_iff₀ he).mpr ha)] with i hi
  simpa only [← Real.rpow_mul (C.k_pos i).le,div_mul_cancel₀ _ he.ne'] using
    Real.rpow_le_rpow (C.kpow_pos i _).le hi he.le

lemma HasPowerOrder.rpow (h : C.HasPowerOrder f d) (e : ℝ) : C.HasPowerOrder (fun i ↦ f i ^ e) (d*e) := by
  have pos := h.pos.mono fun _ ↦ le_of_lt
  have aux (e : ℝ) (he : 0 ≤ e) : C.HasPowerOrder (fun i ↦ f i ^ e) (d*e) :=
    ⟨h.rate.rpow pos he,h.hi.rpow he⟩
  rcases le_total 0 e with he|he
  · exact aux _ he
  have t := (aux _ (neg_nonneg.mpr he)).inv
  rw [mul_neg,neg_neg] at t
  exact t.congr (pos.mono fun i hi ↦ by simp [Real.rpow_neg hi])

lemma HasPowerOrder.pow (h : C.HasPowerOrder f d) (n : ℕ) : C.HasPowerOrder (fun i ↦ f i ^ n) (d*n) := by
  simpa using h.rpow n

lemma HasPowerOrder.ceil (h : C.HasPowerOrder f d) (hd : 0 ≤ d) : C.HasPowerOrder (fun i ↦ (⌈f i⌉₊ : ℝ)) d :=
  ⟨h.rate.ceil hd,h.hi.of_le (.of_forall fun _ ↦ Nat.le_ceil _)⟩

lemma HasPowerOrder.floor (h : C.HasPowerOrder f d) (hd : 0 < d) : C.HasPowerOrder (fun i ↦ (⌊f i⌋₊ : ℝ)) d := by
  refine ⟨h.rate.floor,(h.add_rate (C.sub_const (-1 : ℝ)) hd).hi.of_le ?_⟩
  exact .of_forall fun i ↦ show f i + -1 ≤ (⌊f i⌋₊ : ℝ) by linarith [Nat.lt_floor_add_one (f i)]

lemma hasPowerOrder_iff_log : C.HasPowerOrder f d ↔ (∀ᶠ i in C.U, 0 < f i) ∧
    Tendsto (fun i ↦ Real.log (f i) / C.lk i) C.U (𝓝 d) := by
  refine ⟨fun h ↦ ⟨h.pos, tendsto_order.2 ⟨fun e he ↦ ?_,fun e he ↦ ?_⟩⟩, ?_⟩
  · filter_upwards [h.hi.gt he] with i hi
    rw [lt_div_iff₀ (C.lk_pos i),lk,← Real.log_rpow (C.k_pos i)]
    exact Real.log_lt_log (C.kpow_pos i _) hi
  · filter_upwards [h.pos,h.rate.lt he] with i hi hj
    rw [div_lt_iff₀ (C.lk_pos i),lk,← Real.log_rpow (C.k_pos i)]
    exact Real.log_lt_log hi hj
  rintro ⟨h,j⟩
  constructor
  · intro e he
    filter_upwards [h,j.eventually (ge_mem_nhds he)] with i hi hj
    rwa [Real.norm_of_nonneg hi.le, ← Real.log_le_log_iff hi (C.kpow_pos i _),
      Real.log_rpow (C.k_pos i), ← lk, ← div_le_iff₀ (C.lk_pos i)]
  · intro e he
    filter_upwards [h,j.eventually (le_mem_nhds he)] with i hi hj
    rwa [← Real.log_le_log_iff (C.kpow_pos i _) hi,
      Real.log_rpow (C.k_pos i), ← lk, ← le_div_iff₀ (C.lk_pos i)]

lemma HasPowerOrder.log (h : C.HasPowerOrder f d) : Tendsto (fun i ↦ Real.log (f i) / C.lk i) C.U (𝓝 d) :=
  (hasPowerOrder_iff_log.mp h).2

lemma hasPowerOrder_exp {x : I → ℝ} (h : Tendsto (fun i ↦ x i / C.lk i) C.U (𝓝 d)) :
    C.HasPowerOrder (fun i ↦ Real.exp (x i)) d :=
  hasPowerOrder_iff_log.mpr ⟨.of_forall fun _ ↦ Real.exp_pos _,by simpa⟩

lemma hasPowerOrder_rpow {x : I → ℝ} (h : Tendsto x C.U (𝓝 d)) :
    C.HasPowerOrder (fun i ↦ C.k i ^ x i) d :=
  hasPowerOrder_iff_log.mpr ⟨.of_forall fun _ ↦ C.kpow_pos ..,
    h.congr fun i ↦ by rw [Real.log_rpow (C.k_pos i), ← lk, mul_div_cancel_right₀ _ (C.lk_pos i).ne']⟩

lemma rate_or_hi (C : GrowthScale I) [Norm A] (x : I → A) (d : ℝ) :
    C.Rate x d ∨ C.PowerLowerBound (fun i ↦ ‖x i‖) d := by
  by_cases h : ∀ᶠ i in C.U, ‖x i‖ ≤ C.k i ^ d
  · exact .inl (rate_of h)
  rw [← Ultrafilter.eventually_not] at h
  exact .inr (powerLowerBound_of (h.mono fun _ hi ↦ le_of_not_ge hi))

lemma exists_hasPowerOrder (h : C.Rate f d) (l : C.PowerLowerBound f e) : ∃ a, C.HasPowerOrder f a := by
  let s := {a | C.Rate f a}
  have dne : s.Nonempty := ⟨d,h⟩
  have dbd : BddBelow s := ⟨e, fun _ h ↦ Rate.vs_le h l⟩
  refine ⟨sInf s, ?_, ?_⟩
  · intro a ha
    obtain ⟨_,h,hb⟩ := exists_lt_of_csInf_lt dne ha
    exact h _ hb
  · intro a ha
    have bn : ¬ (∀ᶠ i in C.U, f i < C.k i ^ a) := fun h ↦
      ha.not_ge <| csInf_le dbd <| rate_of_le <| (l.pos.and h).mono fun _ t ↦ ⟨t.1.le,t.2.le⟩
    simpa only [not_lt] using Ultrafilter.eventually_not.mpr bn

/-! ## Polynomial growth -/

section
variable [Norm A] [Norm B] {x x' : I → A} {y : I → B}

lemma Poly.of_norm_le (h : C.Poly x) (h' : ∀ᶠ i in C.U, ‖y i‖ ≤ ‖x i‖) : C.Poly y :=
  let ⟨_,_,h⟩ := h.rate
  (h.of_norm_le h').poly

lemma Poly.of_bound (h : C.Poly f) (h' : ∀ᶠ i in C.U, ‖y i‖ ≤ f i) : C.Poly y :=
  let ⟨_,_,h⟩ := h.rate
  (h.of_bound h').poly

lemma Poly.of_le (h : C.Poly f) (h' : ∀ᶠ i in C.U, 0 ≤ g i ∧ g i ≤ f i) : C.Poly g :=
  let ⟨_,_,h⟩ := h.rate
  (h.of_le h').poly

lemma Poly.congr (h : C.Poly x) (h' : x =ᶠ[↑C.U] x') : C.Poly x' :=
  let ⟨_,_,h⟩ := h.rate
  (h.congr h').poly

lemma poly_const (C : GrowthScale I) (a : A) : C.Poly (fun _ ↦ a) := (C.sub_const a).poly

end

section
variable [SeminormedAddCommGroup A] {x y : I → A}

lemma Poly.norm (h : C.Poly x) : C.Poly (fun i ↦ ‖x i‖) :=
  let ⟨_,_,h⟩ := h.rate
  h.norm.poly

lemma Poly.neg (h : C.Poly x) : C.Poly (fun i ↦ -x i) :=
  let ⟨_,_,h⟩ := h.rate
  h.neg.poly

lemma Poly.add (h : C.Poly x) (j : C.Poly y) : C.Poly (fun i ↦ x i + y i) := by
  rw [poly_iff] at h j ⊢
  exact h.add j

lemma Poly.sub (h : C.Poly x) (j : C.Poly y) : C.Poly (fun i ↦ x i - y i) := by
  rw [poly_iff] at h j ⊢
  exact h.sub j

end

section
variable [SeminormedRing A] {x y : I → A}

lemma Poly.mul (h : C.Poly x) (j : C.Poly y) : C.Poly (fun i ↦ x i * y i) := by
  rw [poly_iff] at h j ⊢
  exact h.mul j

lemma Poly.pow (h : C.Poly x) (n : ℕ) : C.Poly (fun i ↦ x i ^ n) :=
  let ⟨_,_,h⟩ := h.rate
  (h.pow n).poly

end

lemma Poly.floor (h : C.Poly f) : C.Poly (fun i ↦ (⌊f i⌋₊ : ℝ)) :=
  let ⟨_,_,h⟩ := h.rate
  h.floor.poly

lemma Poly.ceil (h : C.Poly f) : C.Poly (fun i ↦ (⌈f i⌉₊ : ℝ)) :=
  let ⟨_,hd,h⟩ := h.rate
  (h.ceil hd.le).poly

lemma Poly.log (h : C.Poly f) (j : ∀ᶠ i in C.U, 1 ≤ f i) :
    C.Sub (fun i ↦ Real.log (f i)) := by
  obtain ⟨d,_,h⟩ := h
  apply (C.lk_sub.const_mul d).of_le
  filter_upwards [h,j] with i hi hj
  refine ⟨Real.log_nonneg hj, ?_⟩
  rw [lk,← Real.log_rpow (C.k_pos i)]
  exact Real.log_le_log (one_pos.trans_le hj) ((le_abs_self _).trans hi)

lemma HasPowerOrder.log_sub (h : C.HasPowerOrder f d) : C.Sub (fun i ↦ Real.log (f i)) :=
  ((sub_of_tendsto h.log).mul_sub C.lk_sub).congr <|
    .of_forall fun i ↦ div_mul_cancel₀ _ (C.lk_pos i).ne'

lemma poly_pi {J : Type*} [Fintype J] [SeminormedAddGroup A]
    {x : I → J → A} (h : ∀ j, C.Poly (fun i ↦ x i j)) : C.Poly x := by
  choose d _ hd using fun j ↦ (h j).rate
  obtain ⟨a,ha⟩ := (Set.finite_range d).bddAbove
  exact (rate_pi (fun j ↦ (hd j).mono (ha (Set.mem_range_self j)))).poly

/-! ## Reindexing -/

section
variable {J : Type} {V : Ultrafilter J} {u : J → I} [Norm A] {x : I → A}

lemma Rate.along (h : C.Rate x d) (hu : Tendsto u V C.U) :
    (C.along u hu).Rate (fun j ↦ x (u j)) d :=
  fun _ he ↦ hu.eventually (h _ he)

lemma PowerLowerBound.along (h : C.PowerLowerBound f d) (hu : Tendsto u V C.U) :
    (C.along u hu).PowerLowerBound (fun j ↦ f (u j)) d :=
  fun _ he ↦ hu.eventually (h _ he)

lemma HasPowerOrder.along (h : C.HasPowerOrder f d) (hu : Tendsto u V C.U) :
    (C.along u hu).HasPowerOrder (fun j ↦ f (u j)) d :=
  ⟨h.rate.along hu,h.hi.along hu⟩

lemma Poly.along (h : C.Poly x) (hu : Tendsto u V C.U) :
    (C.along u hu).Poly (fun j ↦ x (u j)) :=
  let ⟨_,_,h⟩ := h.rate
  (h.along hu).poly

end

/-! ## Interfaces for `scl only`

Use

```
  apply GrowthScale.prep; scl only [C.sclData, hf.out]
```

etc.; see `Arith.Scl` for documentation and usage restrictions on
the tactic. This lets the solver reason with bounds such as
`k ^ (d + t⁻¹)` where `t` is a fresh large parameter.
Use `C.grows` for `C.sclData` if not needing the facts about `C.a`.
Mind performance: keep problems reasonably small;
of course explicit proofs are good too, particularly for simple steps.

Examples:

```

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open Filter Real

example (C : GrowthScale) (f g : ℕ → ℝ) (a : ℝ) (hf : C.Sub f) (hg : C.Rate g 1) :
    ∀ᶠ i in C.U, g i * f i ^ 2 + a ≤ C.k i ^ (1 + C.a) :=
  ((hg.mul_sub (hf.pow_sub 2)).add_const a (by norm_num)).le (by linarith [C.a_pos])

example (C : GrowthScale) (f g : ℕ → ℝ) (a : ℝ) (hf : C.Sub f) (hg : C.Rate g 1) :
    ∀ᶠ i in C.U, g i * f i ^ 2 + a ≤ C.k i ^ (1 + C.a) := by
  apply GrowthScale.prep; scl only [C.sclData,hf.out,hg.out]

example (C : GrowthScale) (f g : ℕ → ℝ) (hf : C.Sub f) (hg : C.HasPowerOrder g (1 - C.a)) :
    ∀ᶠ i in C.U, (g i + 1) * |f i| * log (C.k i) + C.k i / g i ≤ C.k i := by
  apply GrowthScale.prep; scl only [C.sclData,hf.out,hg.out]

example (C : GrowthScale) (f g : ℕ → ℕ)
    (hf : C.Sub (fun i ↦ (f i : ℝ))) (hg : C.Poly (fun i ↦ (g i : ℝ))) :
    C.Sub (fun i ↦ (f i : ℝ) * log (1 + g i)) := by
  intro e he
  apply GrowthScale.prep; scl only [C.grows,hf.out,hg.out,he]

example (C : GrowthScale) (f g h : ℕ → ℝ)
    (hf : C.Rate f 1) (hg : C.HasPowerOrder g (1-C.a)) (hh : C.PowerLowerBound h (1+C.a)) :
    ∀ᶠ i in C.U, exp (f i) * (g i ^ 2 * exp (-h i)) / g i ≤ C.k i ^ (-100:ℝ) := by
  apply GrowthScale.prep; scl only [C.sclData,hf.out,hg.out,hh.out]

example (C : GrowthScale) (f g : ℕ → ℕ)
    (hf : C.Sub (fun i ↦ (f i : ℝ))) (hg : C.Poly (fun i ↦ (g i : ℝ))) :
    ∀ᶠ i in C.U,
      let D := f i + ⌈log (1 + g i)⌉₊
      2^(D^2) ≤ exp (C.k i ^ C.a) := by
  apply GrowthScale.prep; scl only [C.sclData,hf.out,hg.out]

example (C : GrowthScale) (f g : ℕ → ℝ) (d : ℝ)
    (hf : C.Rate f d) (hg : C.Rate g d) : C.Rate (fun i ↦ f i + g i) d := by
  intro e he
  apply GrowthScale.prep; scl only [C.grows,hf.out,hg.out,he]

end OAI.NumberTheory.Transcendence.PadicSchanuel
```

-/

lemma sclData (C : GrowthScale I) :
    Tendsto C.k C.U atTop ∧ 0 < C.a ∧ C.a < 1/10000 :=
  ⟨C.grows,C.a_pos,C.a_lt⟩

lemma prep {p : Prop} (h : ∀ᶠ _t : ℝ in atTop, p) : p :=
  h.exists.choose_spec

lemma Rate.out [Norm A] {x : I → A} (h : C.Rate x d) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ i in C.U, ‖x i‖ ≤ C.k i ^ (d + t⁻¹) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with _ ht
  exact h _ (lt_add_of_pos_right _ (inv_pos.mpr ht))

lemma PowerLowerBound.out (h : C.PowerLowerBound f d) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ i in C.U, C.k i ^ (d - t⁻¹) ≤ f i := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with _ ht
  exact h _ (sub_lt_self _ (inv_pos.mpr ht))

lemma HasPowerOrder.out (h : C.HasPowerOrder f d) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ i in C.U,
      C.k i ^ (d - t⁻¹) ≤ f i ∧ f i ≤ C.k i ^ (d + t⁻¹) := by
  filter_upwards [h.hi.out,h.rate.out] with _ u v
  filter_upwards [u,v] with _ hi hj
  exact ⟨hi,(le_abs_self _).trans hj⟩

section
variable [Norm A] {x : I → A}

def Poly.index (h : C.Poly x) := Exists.choose h

lemma Poly.out (h : C.Poly x) :
    0 < h.index ∧ ∀ᶠ i in C.U, ‖x i‖ ≤ C.k i ^ h.index :=
  Exists.choose_spec h

end

end OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
