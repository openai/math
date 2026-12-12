module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFPivot

/-!
# Principal ideal theorem on the annulus

In fact width division works. For a trial ratio in the endpoint fields, we
seek z whose errors have lo-pivot > 0 and hi-pivot ≤ 0 (or vanish). At each
scale c, we only require this for errors larger than c on lo, c^p on hi.

To improve scale, first correct lo by digits at k ≤ 0 costing at most c^p
on hi. Then correct hi by digits at k > 0. This costs *strictly less* than
c on lo by a fixed factor. Thus both corrections can leave the errors good
at the improved scale. They converge to a solution.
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

namespace Frame

variable (M : Frame p)

private def OK (g : ℤ → Prop) (x : M.L) (c : ℝ) := ‖x‖ ≤ c ∨ g (M.pivot x)

variable {M} {g : ℤ → Prop} {c : ℝ}

private lemma OK.move {x y : M.L} (h : OK M g x c) (e : ‖x-y‖ ≤ c) : OK M g y c := by
  rcases le_or_gt ‖x‖ c with h'|h'
  · exact Or.inl (bound_move e h')
  exact Or.inr (M.pivot_close (e.trans_lt h') ▸ h.resolve_left h'.not_ge)

private lemma poly_OK {σ} (h : M.Endpt σ) {s a}
    (hs : ∀ i ∈ s, g i) (hc : 0 ≤ c) : OK M g (σ (M.poly s a)) c := by
  by_cases hy : σ (M.poly s a) = 0
  · exact Or.inl (by rwa [hy,norm_zero])
  exact Or.inr (hs _ (h.pivot_poly (Close.refl hy)).1)

private lemma correct {σ} (h : M.Endpt σ) {x : M.L} {c d : ℝ}
    (hx : OK M g x c) (hc : 0 < c) (hd : 0 < d) :
    ∃ z : M.A, ‖σ z‖ ≤ c ∧ OK M g (x - σ z) d ∧
      ∀ τ, M.Endpt τ → OK M (fun i => ¬ g i) (τ z) 0 := by
  classical
  rcases hx with hx|hx
  swap
  · exact ⟨0,by simpa using hc.le,Or.inr (by simpa using hx),fun τ _ => Or.inl (by simp)⟩
  obtain ⟨s,a,e⟩ : ∃ s a, ‖x - σ (M.poly s a)‖ < min c d := by
    rcases h with rfl|rfl
    · exact M.approx_lo x (lt_min hc hd)
    · exact M.approx_hi x (lt_min hc hd)
  rw [lt_min_iff] at e
  let S := s.filter g
  let U := s.filter (fun i => ¬ g i)
  have f : σ (M.poly S a) + σ (M.poly U a) = σ (M.poly s a) := by
    rw [← map_add]
    exact congrArg σ (Finset.sum_filter_add_sum_filter_not ..)
  refine ⟨M.poly U a, ?_, ?_, fun τ ht =>
    poly_OK ht (fun _ hi => (Finset.mem_filter.mp hi).2) le_rfl⟩
  · rw [poly,map_sum]
    exact norm_sum_le_of_forall_le_of_nonneg hc.le
      (fun i hi => (h.term_le _ (Finset.mem_filter.mp hi).1).trans (bound_move e.1.le hx))
  · have he : OK M g (σ (M.poly S a)) d :=
      poly_OK h (fun _ hi => (Finset.mem_filter.mp hi).2) hd.le
    apply he.move
    rw [norm_sub_rev,sub_sub,add_comm,f]
    exact e.2.le

variable (M)

private lemma step {δ c : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hδp : δ^p = (p : ℝ)⁻¹) (hc : 0 < c)
    {x y : M.L} (hx : OK M (0 < ·) x c) (hy : OK M (· ≤ 0) y (c^p)) :
    ∃ z : M.A, ‖z‖ ≤ max c (c^p) ∧ OK M (0 < ·) (x - M.lo z) (δ*c) ∧
      OK M (· ≤ 0) (y - M.hi z) ((δ*c)^p) := by
  have hp := primeFacts p
  obtain ⟨a,al,ax,ap⟩ := correct M.low hx hc (mul_pos hδ hc)
  have ah : ‖M.hi a‖ ≤ c^p := by
    rcases ap _ M.high with h|h
    · exact h.trans (by positivity)
    have t : (p : ℝ) ^ M.pivot (M.hi a) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hp.2.1.le (not_lt.mp h)
    exact (M.hi_bound a).trans
      ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) t)).trans
        (pow_le_pow_left₀ (norm_nonneg _) al _))
  have hy' : OK M (· ≤ 0) (y - M.hi a) (c^p) := hy.move (by rwa [sub_sub_cancel])
  obtain ⟨b,bh,by',bp⟩ := correct M.high hy' (pow_pos hc p) (pow_pos (mul_pos hδ hc) p)
  have bl : ‖M.lo b‖ ≤ δ*c := by
    rcases bp _ M.low with h|h
    · exact h.trans (by positivity)
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hp.1.ne_zero,
      mul_pow,hδp,le_inv_mul_iff₀ hp.2.2.1]
    refine le_trans ?_ ((M.lo_bound b).trans bh)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have t : (p : ℝ) ≤ (p : ℝ)^M.pivot (M.lo b) := by
      nth_rw 1 [← zpow_one (p : ℝ)]
      exact zpow_le_zpow_right₀ hp.2.1.le (by omega)
    exact t.trans (by
      simpa using pow_le_pow_right₀ (hp.2.1.le.trans t)
        (show 1 ≤ p-1 from Nat.sub_pos_of_lt hp.1.one_lt))
  refine ⟨a+b,(norm_add_le_max ..).trans (max_le ?_ ?_),?_,?_⟩
  · rw [M.norm_A]; exact max_le_max al ah
  · rw [M.norm_A]
    exact max_le_max (bl.trans (mul_le_of_le_one_left hc.le hδ'.le)) bh
  · rw [map_add, ← sub_sub]
    exact ax.move (by rwa [sub_sub_cancel])
  · rwa [map_add, ← sub_sub]

end Frame

lemma refinePoints {X : Type*} [MetricSpace X] [IsUltrametricDist X] [CompleteSpace X]
    {c : ℕ → ℝ} (hc : Antitone c) (ht : Tendsto c atTop (𝓝 0)) (P : ℕ → X → Prop)
    (h0 : ∃ x, P 0 x)
    (hs : ∀ n x, P n x → ∃ y, P (n+1) y ∧ dist x y ≤ c n) :
    ∃ u : ℕ → X, ∃ x, Tendsto u atTop (𝓝 x) ∧ (∀ n, P n (u n)) ∧ ∀ n, dist (u n) x ≤ c n := by
  choose f hf using (show ∀ n (x : {x // P n x}), ∃ y : {y // P (n+1) y},
      dist x.val y.val ≤ c n by
    rintro n ⟨x,h⟩; obtain ⟨y,hy,e⟩ := hs n x h; exact ⟨⟨y,hy⟩,e⟩)
  let u (n) : {x // P n x} := Nat.rec ⟨_,h0.choose_spec⟩ f n
  let v (n) := (u n).val
  have hd n m (h : n ≤ m) : dist (v n) (v m) ≤ c n := by
    induction m, h using Nat.le_induction with
    | base => rw [dist_self]; exact dist_nonneg.trans (hf n (u n))
    | succ m h ih =>
      exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ih ((hf m (u m)).trans (hc h)))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' c hd ht)
  exact ⟨v,x,hx,fun n => (u n).prop,fun n => le_of_tendsto
    (tendsto_const_nhds.dist hx) ((eventually_ge_atTop n).mono fun _ h => hd n _ h)⟩

namespace Frame

variable (M : Frame p)

private lemma OK.limit {g} {u : ℕ → M.L} {x} (hu : Tendsto u atTop (𝓝 x)) {c}
    (hc : Tendsto c atTop (𝓝 0)) (h : ∀ n, OK M g (u n) (c n)) :
    x ≠ 0 → g (M.pivot x) := by
  intro hx
  have hp := norm_pos_iff.mpr hx
  obtain ⟨n,hd,hc⟩ := ((Metric.tendsto_nhds.mp hu _ hp).and (hc.eventually (gt_mem_nhds hp))).exists
  have he : Close x (u n) := by rwa [Close, norm_sub_rev, ← dist_eq_norm]
  rw [M.pivot_close he]
  exact (h n).resolve_left (not_le.mpr (hc.trans_eq he.eq))

lemma approximate_pivots (x y : M.L) :
    ∃ z : M.A, (x - M.lo z ≠ 0 → 0 < M.pivot (x - M.lo z)) ∧
      (y - M.hi z ≠ 0 → M.pivot (y - M.hi z) ≤ 0) := by
  obtain ⟨C,hC⟩ := exists_gt (max (max ‖x‖ ‖y‖) 1)
  rw [max_lt_iff,max_lt_iff] at hC
  have hp := primeFacts p
  have hp0 := hp.2.2.1
  let δ := (p : ℝ)⁻¹ ^ ((p : ℝ)⁻¹)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := Real.rpow_lt_one (by positivity) hp.2.2.2 (by positivity)
  have hdp : δ ^ p = (p : ℝ)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) hp.1.ne_zero
  have hpos := zero_lt_one.trans hC.2
  let c (n : ℕ) := δ^n * C
  have cpos (n) : 0 < c n := by unfold c; positivity
  have ht : Tendsto c atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').mul_const C
  have ht' : Tendsto (fun n => c n ^ p) atTop (𝓝 0) := by
    simpa [zero_pow hp.1.ne_zero] using ht.pow p
  have htmax : Tendsto (fun n => max (c n) (c n ^ p)) atTop (𝓝 0) := by
    simpa using ht.max ht'
  let P n z := OK M (0 < ·) (x - M.lo z) (c n) ∧ OK M (· ≤ 0) (y - M.hi z) (c n ^ p)
  refine (fun ⟨_,z,hz,hu,_⟩ => ?_) (refinePoints ?_ htmax P ?_ ?_)
  · intro i j h
    have h' : c j ≤ c i := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hd.le hd'.le h) hpos.le
    exact max_le_max h' (pow_le_pow_left₀ (cpos _).le h' p)
  · refine ⟨0,Or.inl ?_,Or.inl ?_⟩
    · simpa [c] using hC.1.1.le
    · simp only [map_zero,sub_zero,c,pow_zero,one_mul]
      exact hC.1.2.le.trans (by simpa using pow_le_pow_right₀ hC.2.le hp.1.one_lt.le)
  · rintro n z ⟨hx,hy⟩
    obtain ⟨w,b,l,h⟩ := M.step hd hd' hdp (cpos n) hx hy
    have eq : c (n+1) = δ * c n := by unfold c; rw [pow_succ',mul_assoc]
    refine ⟨z+w,⟨?_,?_⟩,?_⟩
    · rwa [eq,map_add, ← sub_sub]
    · rwa [eq,map_add, ← sub_sub]
    · simpa [dist_comm z (z+w)] using b

  · exact ⟨z,OK.limit M (g:=(0 < ·)) (tendsto_const_nhds.sub ((M.continuous_lo.tendsto z).comp hz))
      ht (fun n => (hu n).1),
      OK.limit M (g:=(· ≤ 0)) (tendsto_const_nhds.sub ((M.continuous_hi.tendsto z).comp hz))
        ht' (fun n => (hu n).2)⟩

theorem width_division (x y : M.A) (hy : y ≠ 0) :
    ∃ z : M.A, x - y*z = 0 ∨ M.width (x - y*z) < M.width y := by
  obtain ⟨z,h,k⟩ := M.approximate_pivots (M.lo x / M.lo y) (M.hi x / M.hi y)
  refine ⟨z, ?_⟩
  by_cases hr : x-y*z = 0
  · exact Or.inl hr
  right
  have eq (σ : M.A →ₐ[ℚ_[p]] M.L) (h : σ y ≠ 0) :
      σ x / σ y - σ z = σ (x-y*z) / σ y := by
    rw [map_sub,map_mul,sub_div,mul_div_cancel_left₀ _ h]
  rw [eq M.lo (M.lo_ne hy), M.pivot_div (M.lo_ne hr) (M.lo_ne hy)] at h
  rw [eq M.hi (M.hi_ne hy), M.pivot_div (M.hi_ne hr) (M.hi_ne hy)] at k
  unfold width
  linarith [h (div_ne_zero (M.lo_ne hr) (M.lo_ne hy)),
    k (div_ne_zero (M.hi_ne hr) (M.hi_ne hy))]

instance : IsPrincipalIdealRing M.A := by
  constructor
  intro I
  by_cases h : I = ⊥
  · subst I; infer_instance
  obtain ⟨y,⟨hy,ny⟩,hmin⟩ := (measure (fun x => (M.width x).toNat)).wf.has_min
    {x | x ∈ I ∧ x ≠ 0} (Submodule.exists_mem_ne_zero_of_ne_bot h)
  refine ⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hy)⟩
  intro x hx
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨z,hz⟩ := M.width_division x y ny
  by_cases e : x-y*z = 0
  · exact ⟨z,sub_eq_zero.mp e⟩
  exfalso
  apply hmin (x-y*z) ⟨I.sub_mem hx (I.mul_mem_right _ hy),e⟩
  change (M.width _).toNat < (M.width _).toNat
  replace hz := hz.resolve_left e
  have := M.width_nonneg (x-y*z)
  omega

lemma prime_of_width {x} (hx : M.width x = 1) : Prime x := by
  have nx : x ≠ 0 := by rintro rfl; simp [width] at hx
  refine Irreducible.prime ⟨fun h => by linarith [M.width_unit h], ?_⟩
  rintro y z rfl
  obtain ⟨ny,nz⟩ := mul_ne_zero_iff.mp nx
  rw [M.unit_iff_width ny,M.unit_iff_width nz]
  rw [M.width_mul ny nz] at hx
  have := M.width_nonneg y
  have := M.width_nonneg z
  omega

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
