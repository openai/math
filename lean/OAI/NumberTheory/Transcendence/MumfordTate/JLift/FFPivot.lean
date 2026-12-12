module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFFrame

/-!
# Digit expansions, endpoints and pivot

No infinite digit expansion on completions is needed. Instead we use finite
digit approximations simultaneously on both endpoints.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p

open IsUltrametricDist

section Ultra

variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
  {x y z : E} {C : ℝ}

lemma tri (h : ‖x-y‖ ≤ C) (h' : ‖y-z‖ ≤ C) : ‖x-z‖ ≤ C := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max ..).trans (max_le h h')

lemma tri_lt (h : ‖x-y‖ < C) (h' : ‖y-z‖ < C) : ‖x-z‖ < C := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max ..).trans_lt (max_lt h h')

lemma norm_sub_max (x y : E) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

lemma bound_move (h : ‖x-y‖ ≤ C) (h' : ‖x‖ ≤ C) : ‖y‖ ≤ C :=
  sub_sub_cancel x y ▸ (norm_sub_max x (x-y)).trans (max_le h' h)

lemma bound_move_lt (h : ‖x-y‖ < C) (h' : ‖x‖ < C) : ‖y‖ < C :=
  sub_sub_cancel x y ▸ (norm_sub_max x (x-y)).trans_lt (max_lt h' h)

@[expose] def Close (x y : E) : Prop := ‖x-y‖ < ‖x‖

lemma Close.eq (h : Close x y) : ‖x‖ = ‖y‖ := by
  unfold Close at h
  rw [sub_eq_add_neg] at h
  exact (norm_eq_of_add_norm_lt_max (lt_max_of_lt_left h)).trans (norm_neg _)

lemma Close.symm (h : Close x y) : Close y x := by
  rw [Close, norm_sub_rev, ← h.eq]; exact h

lemma Close.trans (h : Close x y) (h' : Close y z) : Close x z :=
  tri_lt h (by rw [h.eq]; exact h')

omit [IsUltrametricDist E] in
lemma Close.ne (h : Close x y) : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)

omit [IsUltrametricDist E] in
lemma Close.refl (hx : x ≠ 0) : Close x x := by simp [Close,hx]

lemma sum_lt {ι : Type*} {s : Finset ι} {f : ι → E} (hC : 0 < C)
    (h : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa
  obtain ⟨i,hi,e⟩ := IsNonarchimedean.finset_image_add_of_nonempty (f := fun x : E => ‖x‖) f norm_add_le_max hs
  exact e.trans_lt (h i hi)

end Ultra

lemma Close.mul {E : Type*} [NormedField E] [IsUltrametricDist E]
    {x y z w : E} (h : Close x y) (h' : Close z w) : Close (x*z) (y*w) := by
  rw [Close, norm_mul]
  apply tri_lt (y:=y*z)
  · rw [← sub_mul, norm_mul]; exact mul_lt_mul_of_pos_right h (norm_pos_iff.mpr h'.ne)
  · rw [← mul_sub,norm_mul,← h.eq]; exact mul_lt_mul_of_pos_left h' (norm_pos_iff.mpr h.ne)

namespace Frame

variable (M : Frame p)

@[expose] def Endpt (σ : M.A →ₐ[ℚ_[p]] M.L) := σ = M.lo ∨ σ = M.hi

lemma low : M.Endpt M.lo := Or.inl rfl
lemma high : M.Endpt M.hi := Or.inr rfl

variable {M} {σ : M.A →ₐ[ℚ_[p]] M.L}

lemma Endpt.bound (h : M.Endpt σ) (x) : ‖σ x‖ ≤ ‖x‖ := by
  rcases h with rfl|rfl
  · exact M.norm_lo_le _
  · exact M.norm_hi_le _

lemma Endpt.has (h : M.Endpt σ) (k) {a} (ha : a ≠ 0) : M.R.Has p ‖σ (M.mon k a)‖ k := by
  rcases h with rfl|rfl
  · exact M.has_lo_mon _ ha
  · exact M.has_hi_mon _ ha

variable (M)

/-- Truncations approximate a scaled integral element. -/
lemma tendsto_expand (k) (a) (x) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, M.mon (k+i) (a * emb (digit i x))) atTop
      (𝓝 (M.mon k a * M.of x)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (primeFacts p).2.2.2
  have hi (n : ℕ) : ‖(p : M.A)^n‖ = (p : ℝ)⁻¹ ^ n := by
    rw [← map_natCast (algebraMap ℚ_[p] M.A), ← map_pow, norm_algebraMap', norm_pow, norm_p]
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (show Tendsto (fun n => ‖M.mon k a‖ * (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) from by
      simpa using h.const_mul ‖M.mon k a‖))
  intro n
  rw [dist_comm,dist_eq_norm,M.mon_expand k a x n,add_sub_cancel_left]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (M.norm_of_le _)).trans_eq
      (hi n))) (norm_nonneg _))

@[expose] def poly (s : Finset ℤ) (a : ℤ → F) := ∑ i ∈ s, M.mon i (a i)

/-- Simultaneous digit expansions at both endpoints. -/
lemma approx (y : M.A) {ε : ℝ} (hε : 0 < ε) : ∃ s a, ‖y - M.poly s a‖ < ε := by
  obtain ⟨z,hz⟩ := M.density.exists_dist_lt y hε
  obtain ⟨k,a,x,rfl⟩ := Raw.mon_repr z
  rw [dist_eq_norm,map_mul, ← mon_inc, ← of_eq] at hz
  obtain ⟨N,hN⟩ := (Metric.tendsto_nhds.mp (M.tendsto_expand k a x) ε hε).exists
  rw [dist_comm,dist_eq_norm] at hN
  refine ⟨(Finset.range N).image (fun i : ℕ => k+i), fun j => a * emb (digit (j-k).toNat x),
    tri_lt hz ?_⟩
  rw [poly, Finset.sum_image]
  · simpa using hN
  · intro i _ j _ h; dsimp only at h; omega

variable {M}

variable {s : Finset ℤ} {a : ℤ → Flat p}

lemma Endpt.dominant_of_max (h : M.Endpt σ) {i} (hi : i ∈ s) (ha : a i ≠ 0)
    (hm : ∀ j ∈ s, ‖σ (M.mon j (a j))‖ ≤ ‖σ (M.mon i (a i))‖) :
    Close (σ (M.mon i (a i))) (σ (M.poly s a)) := by
  have pos := norm_pos_iff.mpr ((M.mon_unit i ha).map σ).ne_zero
  rw [Close,norm_sub_rev,poly,map_sum, ← Finset.add_sum_erase _ _ hi, add_sub_cancel_left]
  refine sum_lt pos ?_
  intro j hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  by_cases haj : a j = 0
  · simpa [haj,M.mon_zero] using pos
  exact (hm j hj).lt_of_ne (fun he => hne ((h.has j haj).unique (by rw [he]; exact h.has i ha)))

lemma Endpt.term_le (h : M.Endpt σ) (a : ℤ → F) {j} (hj : j ∈ s) :
    ‖σ (M.mon j (a j))‖ ≤ ‖σ (M.poly s a)‖ := by
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => ‖σ (M.mon i (a i))‖) ⟨_,hj⟩
  refine (hm _ hj).trans ?_
  by_cases ha : a i = 0
  · simp [ha,M.mon_zero]
  exact (h.dominant_of_max hi ha hm).eq.le

lemma Endpt.dominant (h : M.Endpt σ) {x} (hc : Close x (σ (M.poly s a))) :
    ∃ i ∈ s, a i ≠ 0 ∧ Close x (σ (M.mon i (a i))) := by
  have hp := norm_pos_iff.mpr hc.symm.ne
  obtain ⟨i,hi,he⟩ : ∃ i ∈ s, ‖σ (M.poly s a)‖ ≤ ‖σ (M.mon i (a i))‖ := by
    by_contra! h
    exact (lt_irrefl ‖σ (M.poly s a)‖) (by simpa [poly,map_sum] using sum_lt hp h)
  have ha : a i ≠ 0 := fun e => by
    simpa [e,M.mon_zero] using (hp.trans_le he)
  exact ⟨i,hi,ha,hc.trans (h.dominant_of_max hi ha
    (fun _ hj => (h.term_le _ hj).trans he)).symm⟩

lemma Endpt.approx_map (h : M.Endpt σ) (x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s a, ‖σ x - σ (M.poly s a)‖ < ε := by
  obtain ⟨s,a,e⟩ := M.approx x hε
  exact ⟨s,a,by rw [← map_sub]; exact (h.bound _).trans_lt e⟩

variable (M)

/-! ### Density

The completion at lo, even before inverting, already contains all fractions:
any nonzero element in lo's image has a dominant monomial, so its ratio to
an obvious unit is a unit by geometric series.
-/

lemma close_mul_iff {y z : M.L} (hy : y ≠ 0) : Close y (y*z) ↔ ‖1-z‖ < 1 := by
  rw [Close,show y - y*z = y*(1-z) by ring, norm_mul]
  constructor
  · exact fun h => lt_of_mul_lt_mul_left (by rwa [mul_one]) (norm_nonneg y)
  · exact fun h => mul_lt_of_lt_one_right (norm_pos_iff.mpr hy) h

lemma dense_lo : DenseRange M.lo := by
  let V := M.lo.range.topologicalClosure
  have : CompleteSpace V := M.lo.range.isClosed_topologicalClosure.completeSpace_coe
  let j := M.lo.codRestrict V (fun x => subset_closure (M.lo.mem_range_self x))
  suffices hu : ∀ x, M.lo x ≠ 0 → IsUnit (j x) by
    intro x
    change x ∈ V
    refine closure_minimal ?_ (M.lo.range.isClosed_topologicalClosure) (M.denseFrac x)
    rintro _ ⟨a,b,rfl⟩
    by_cases hb : M.lo (M.inc b) = 0
    · rw [hb, div_zero]; exact V.zero_mem
    obtain ⟨y,hy⟩ := (hu _ hb).dvd (a:=j (M.inc a))
    rw [show M.lo (M.inc a) / M.lo (M.inc b) = y by
      rw [div_eq_iff hb,mul_comm]; exact congrArg Subtype.val hy]
    exact y.prop
  intro x hx
  obtain ⟨_,a,h⟩ := M.low.approx_map x (norm_pos_iff.mpr hx)
  obtain ⟨i,_,ha,hc⟩ := M.low.dominant h
  have hu := M.mon_unit i ha
  obtain ⟨z,rfl⟩ := hu.dvd (a:=x)
  rw [map_mul] at hc
  have hz : ‖(1 - j z)‖ < 1 := (M.close_mul_iff hc.symm.ne).mp hc.symm
  rw [map_mul]
  exact (hu.map j).mul (by simpa using isUnit_one_sub_of_norm_lt_one hz)

lemma approx_lo (x : M.L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s a, ‖x - M.lo (M.poly s a)‖ < ε := by
  obtain ⟨y,hy⟩ := M.dense_lo.exists_dist_lt x hε
  rw [dist_eq_norm] at hy
  obtain ⟨s,a,e⟩ := M.low.approx_map y hε
  exact ⟨s,a,tri_lt hy e⟩

lemma approx_hi (x : M.L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s a, ‖x - M.hi (M.poly s a)‖ < ε := by
  obtain ⟨s,a,e⟩ := M.approx_lo x hε
  choose b hb using (fun i => IsAlgClosed.exists_pow_nat_eq (a i) (primeFacts p).1.pos)
  exact ⟨s,b,by simpa only [poly,map_sum,M.hi_mon,hb] using e⟩

lemma dense_hi : DenseRange M.hi := by
  intro x
  refine Metric.mem_closure_iff.mpr fun _ hε => ?_
  obtain ⟨s,a,e⟩ := M.approx_hi x hε
  exact ⟨_,Set.mem_range_self (M.poly s a),by rwa [dist_eq_norm]⟩

/-! ### Pivot -/

private lemma pivot_ex (x : M.L) :
    ∃ i, (x ≠ 0 → M.R.Has p ‖x‖ i) ∧ (x = 0 → i = 0) := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨_,_,h⟩ := M.approx_lo x (norm_pos_iff.mpr hx)
  obtain ⟨i,_,ha,hc⟩ := M.low.dominant h
  exact ⟨i,fun _ => hc.eq ▸ M.low.has i ha,fun h => (hx h).elim⟩

def pivot (x : M.L) := (M.pivot_ex x).choose

lemma pivot_zero : M.pivot 0 = 0 := (M.pivot_ex 0).choose_spec.2 rfl

lemma has_pivot {x} (hx : x ≠ 0) : M.R.Has p ‖x‖ (M.pivot x) :=
  (M.pivot_ex x).choose_spec.1 hx

lemma pivot_mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.pivot (x*y) = M.pivot x + M.pivot y :=
  (M.has_pivot (mul_ne_zero hx hy)).unique (by
    rw [norm_mul]; exact (M.has_pivot hx).mul (M.has_pivot hy))

lemma p_ne : (p : M.L) ≠ 0 := Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero

lemma pivot_p_zpow (i : ℤ) : M.pivot ((p : M.L)^i) = i :=
  (M.has_pivot (zpow_ne_zero _ M.p_ne)).unique (by rw [norm_zpow,norm_p]; exact M.R.has_p_zpow ..)

lemma pivot_one : M.pivot 1 = 0 := by simpa using M.pivot_p_zpow 0

lemma pivot_p : M.pivot p = 1 := by simpa using M.pivot_p_zpow 1

lemma pivot_close {x y} (h : Close x y) : M.pivot x = M.pivot y :=
  (M.has_pivot h.ne).unique (h.eq ▸ M.has_pivot h.symm.ne)

lemma pivot_div {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.pivot (x/y) = M.pivot x - M.pivot y := by
  rw [eq_sub_iff_add_eq, ← M.pivot_mul (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

variable {M}
lemma Endpt.pivot_mon (h : M.Endpt σ) (k) {a} (ha : a ≠ 0) : M.pivot (σ (M.mon k a)) = k :=
  (M.has_pivot ((M.mon_unit _ ha).map σ).ne_zero).unique (h.has k ha)

lemma Endpt.pivot_poly (h : M.Endpt σ) {x} (hc : Close x (σ (M.poly s a))) :
    M.pivot x ∈ s ∧ a (M.pivot x) ≠ 0 ∧ Close x (σ (M.mon (M.pivot x) (a (M.pivot x)))) := by
  obtain ⟨i,hi,ha,he⟩ := h.dominant hc
  rw [M.pivot_close he,h.pivot_mon i ha]
  exact ⟨hi,ha,he⟩

variable (M)

lemma leading (x) (hx : x ≠ 0) : ∃ a, a ≠ 0 ∧ Close x (M.lo (M.mon (M.pivot x) a)) := by
  obtain ⟨_,_,h⟩ := M.approx_lo x (norm_pos_iff.mpr hx)
  exact ⟨_,(M.low.pivot_poly h).2⟩

lemma term_le (a : ℤ → F) {i} (hi : i ∈ s) : ‖M.mon i (a i)‖ ≤ ‖M.poly s a‖ := by
  rw [norm_A,norm_A]
  exact max_le_max (M.low.term_le a hi) (M.high.term_le a hi)

lemma dense_poly : Dense {x | ∃ s a, x = M.poly s a} := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨s,a,h⟩ := M.approx x hε
  exact ⟨_,⟨s,a,rfl⟩,by rwa [dist_eq_norm]⟩

variable {M} in
private lemma Endpt.boundary (h : M.Endpt σ) {x} (hx : σ x ≠ 0)
    {P : M.A → Prop} (hp : IsClosed {y | P y})
    (hpoly : ∀ s a, Close (σ x) (σ (M.poly s a)) → P (M.poly s a)) : P x := by
  apply hp.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨s,a,e⟩ := M.approx x (lt_min hε (norm_pos_iff.mpr hx))
  rw [lt_min_iff] at e
  exact ⟨_,hpoly s a (by rw [Close, ← map_sub]; exact (h.bound _).trans_lt e.2),
    by rw [dist_eq_norm]; exact e.1⟩

lemma lo_bound (x) :
    ((p : ℝ)^M.pivot (M.lo x))^(p-1) * ‖M.lo x‖^p ≤ ‖M.hi x‖ := by
  by_cases hx : M.lo x = 0
  · simp [hx,(primeFacts p).1.ne_zero]
  refine M.low.boundary hx (P:=fun y =>
      ((p : ℝ)^M.pivot (M.lo x))^(p-1) * ‖M.lo x‖^p ≤ ‖M.hi y‖)
    (isClosed_le continuous_const M.continuous_hi.norm) (fun s a hc => ?_)
  obtain ⟨hi,_,he⟩ := M.low.pivot_poly hc
  rw [he.eq,← M.hi_lo_mon]
  exact M.high.term_le a hi

lemma hi_bound (x) :
    ‖M.hi x‖ ≤ ((p : ℝ)^M.pivot (M.hi x))^(p-1) * ‖M.lo x‖^p := by
  by_cases hx : M.hi x = 0
  · rw [hx,norm_zero]; positivity
  refine M.high.boundary hx (P:=fun y =>
      ‖M.hi x‖ ≤ ((p : ℝ)^M.pivot (M.hi x))^(p-1) * ‖M.lo y‖^p)
    (isClosed_le continuous_const (continuous_const.mul (M.continuous_lo.norm.pow _)))
    (fun s a hc => ?_)
  obtain ⟨hi,_,he⟩ := M.high.pivot_poly hc
  rw [he.eq,M.hi_lo_mon]
  gcongr
  exact M.low.term_le a hi

lemma lo_injective : Function.Injective M.lo := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => norm_eq_zero.mp ?_
  have hh := M.hi_bound x
  rw [hx,norm_zero,zero_pow (primeFacts p).1.ne_zero,mul_zero,norm_le_zero_iff] at hh
  simp [norm_A,hx,hh]

lemma lo_ne {x} (hx : x ≠ 0) : M.lo x ≠ 0 := (map_ne_zero_iff _ M.lo_injective).mpr hx

lemma hi_injective : Function.Injective M.hi := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra h
  have hl := M.lo_ne h
  have hp := (primeFacts p).2.2.1
  exact (show 0 < ‖M.hi x‖ from lt_of_lt_of_le (by positivity) (M.lo_bound x)).ne' (by simp [hx])

lemma hi_ne {x} (hx : x ≠ 0) : M.hi x ≠ 0 := (map_ne_zero_iff _ M.hi_injective).mpr hx

instance : IsDomain M.A := M.lo_injective.isDomain M.lo

lemma pivot_lo_le_hi (x) : M.pivot (M.lo x) ≤ M.pivot (M.hi x) := by
  by_cases hx : x = 0
  · simp [hx]
  have h := (M.lo_bound x).trans (M.hi_bound x)
  have hp := primeFacts p
  rwa [mul_le_mul_iff_of_pos_right (pow_pos (norm_pos_iff.mpr (M.lo_ne hx)) _),
    pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.sub_pos_of_lt hp.1.one_lt).ne',
    zpow_le_zpow_iff_right₀ hp.2.1] at h

@[expose] def width (x : M.A) : ℤ := M.pivot (M.hi x) - M.pivot (M.lo x)

lemma width_nonneg (x) : 0 ≤ M.width x := sub_nonneg.mpr (M.pivot_lo_le_hi _)

lemma width_mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.width (x*y) = M.width x + M.width y := by
  simp only [width,map_mul,M.pivot_mul (M.lo_ne hx) (M.lo_ne hy),
    M.pivot_mul (M.hi_ne hx) (M.hi_ne hy)]
  ring

lemma width_unit {x} (hx : IsUnit x) : M.width x = 0 := by
  obtain ⟨y,hy⟩ := hx.exists_right_inv
  have ny : y ≠ 0 := fun h => zero_ne_one (α:=M.A) (by rw [← hy,h,mul_zero])
  have h : M.width x + M.width y = 0 := by
    rw [← M.width_mul hx.ne_zero ny,hy,width,map_one,map_one,sub_self]
  linarith [M.width_nonneg x,M.width_nonneg y]

lemma leading_unit {x} (hx : x ≠ 0) (hw : M.width x = 0) :
    ∃ a, a ≠ 0 ∧ Close (M.lo x) (M.lo (M.mon (M.pivot (M.lo x)) a)) ∧
      Close (M.hi x) (M.hi (M.mon (M.pivot (M.lo x)) a)) := by
  obtain ⟨s,a,e⟩ := M.approx x (lt_min (norm_pos_iff.mpr (M.lo_ne hx))
    (norm_pos_iff.mpr (M.hi_ne hx)))
  rw [lt_min_iff] at e
  have hl : Close (M.lo x) (M.lo (M.poly s a)) := by
    rw [Close,←map_sub]; exact (M.norm_lo_le _).trans_lt e.1
  have hh : Close (M.hi x) (M.hi (M.poly s a)) := by
    rw [Close,←map_sub]; exact (M.norm_hi_le _).trans_lt e.2
  obtain ⟨_,ha,he⟩ := M.low.pivot_poly hl
  exact ⟨_,ha,he,by rw [← sub_eq_zero.mp hw]; exact (M.high.pivot_poly hh).2.2⟩

lemma unit_of_close {x y} (hy : IsUnit y) (hl : Close (M.lo x) (M.lo y))
    (hh : Close (M.hi x) (M.hi y)) : IsUnit x := by
  obtain ⟨z,rfl⟩ := hy.dvd (a:=x)
  rw [map_mul] at hl hh
  have hz : ‖1 - z‖ < 1 := by
    rw [norm_A,map_sub,map_one,map_sub,map_one, max_lt_iff]
    exact ⟨(M.close_mul_iff hl.symm.ne).mp hl.symm,(M.close_mul_iff hh.symm.ne).mp hh.symm⟩
  exact hy.mul (by simpa using isUnit_one_sub_of_norm_lt_one hz)

lemma unit_iff_width {x} (hx : x ≠ 0) : IsUnit x ↔ M.width x = 0 := by
  refine ⟨M.width_unit, fun hw => ?_⟩
  obtain ⟨_,ha,hl,hh⟩ := M.leading_unit hx hw
  exact M.unit_of_close (M.mon_unit _ ha) hl hh

lemma unit_iff {x} (hx : x ≠ 0) : IsUnit x ↔ M.pivot (M.lo x) = M.pivot (M.hi x) := by
  rw [M.unit_iff_width hx,width,sub_eq_zero,eq_comm]

/-! ### Closed-span formulations -/

lemma approx_closed (x : M.L) :
    x ∈ (AddSubgroup.closure
      {y | ‖y‖ ≤ ‖x‖ ∧ ∃ (k : ℤ) (a : F), y = (p : M.L) ^ k * M.lo (M.teich a)}).topologicalClosure := by
  by_cases hx : x = 0
  · subst x; exact zero_mem _
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,a,h⟩ := M.approx_lo x (lt_min hε (norm_pos_iff.mpr hx))
  rw [lt_min_iff] at h
  refine ⟨M.lo (M.poly s a), ?_, by rw [dist_eq_norm]; exact h.1⟩
  rw [poly,map_sum]
  exact AddSubgroup.sum_mem _ (fun i hi => AddSubgroup.subset_closure
    ⟨(M.low.term_le a hi).trans_eq (Close.eq h.2).symm,i,a i,M.lo_mon ..⟩)

lemma carry_closed (a b) :
    M.lo (M.teich a) + M.lo (M.teich b) - M.lo (M.teich (a+b)) ∈ (AddSubgroup.closure
      {y | ∃ (k : ℤ) (c : F), 1 ≤ k ∧ ‖c‖ ≤ max ‖a‖ ‖b‖ ∧
        y = (p : M.L) ^ k * M.lo (M.teich c)}).topologicalClosure := by
  obtain ⟨c,x,hc,e⟩ := M.carry a b
  rw [← map_add, ← map_sub,e]
  refine mem_closure_of_tendsto
    ((M.continuous_lo.tendsto _).comp (M.tendsto_expand 1 c x))
    (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply,map_sum]
  exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure
    ⟨_,_, by omega, by rw [norm_mul,← hc]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_emb _),
      M.lo_mon ..⟩)

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
