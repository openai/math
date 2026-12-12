module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Minimum
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Slopes

/-! # Convergence, polygons and subspaces

We study possible limits of normalized minima (profiles) and their
relation to subspace costs. In particular:

* Profile ordinates give lower bounds on costs.
* Stable hulls determine profile dimensions at cuts; existence
  of stable hulls at all cuts is equivalent to convergence.
* Convergence gives polygon and face space conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

/-! ## Passing estimates to slopes -/

section
variable {X : Type*} {l : Filter X} {t : X → ℝ} {f g : X → ℝ} {a b : ℝ}

lemma slope_lt_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : a < b) :
    ∀ᶠ x in l, f x < b * t x := by
  filter_upwards [hf.eventually (gt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (div_lt_iff₀ hx).mp h

lemma lt_slope_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : b < a) :
    ∀ᶠ x in l, b * t x < f x := by
  filter_upwards [hf.eventually (lt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (lt_div_iff₀ hx).mp h


lemma slope_le [l.NeBot] (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a))
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, f x ≤ g x + C) : a ≤ b := by
  have hu := hg.add (ht.const_div_atTop C)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto hf hu ?_
  filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hx

lemma slope_congr (ht : Tendsto t l atTop)
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, |f x - g x| ≤ C) :
    Tendsto (fun x => f x / t x) l (𝓝 b) := by
  have hs : Tendsto (fun x => f x / t x - g x / t x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop C)
    filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
    rw [norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg hx]
    exact div_le_div_of_nonneg_right h hx
  simpa only [sub_add_cancel, zero_add] using hs.add hg

lemma slope_linear (ht : Tendsto t l atTop) (b : ℝ) :
    Tendsto (fun x => b * t x / t x) l (𝓝 b) :=
  tendsto_const_nhds.congr'
    ((ht.eventually (eventually_gt_atTop 0)).mono
      fun _ hx => (mul_div_cancel_right₀ b hx.ne').symm)
lemma slope_ordinate {f : X → ℕ → ℝ} {α : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, Tendsto (fun x => f x i / t x) l (𝓝 (α i))) :
    Tendsto (fun x => ordinate (f x) k / t x) l (𝓝 (ordinate α k)) := by
  simp_rw [ordinate, Finset.sum_div]
  exact tendsto_finsetSum _ (fun i hi => h i (Finset.mem_range.mp hi))

end

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t u : ℕ → ℝ} {α β γ : ℕ → ℝ}

lemma Profile.ordinate_limit (h : A.Profile t α) {k : ℕ} (hk : k ≤ Fintype.card d) :
    Tendsto (fun n => ordinate (A.minimum (t n)) k / t n) atTop (𝓝 (ordinate α k)) :=
  slope_ordinate fun i hi => h.tendsto i (hi.trans_le hk)

lemma Profile.comp (h : A.Profile t α) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    A.Profile (t ∘ φ) α :=
  ⟨h.times.comp hφ, fun i hi => (h.tendsto i hi).comp hφ, h.mono, h.sum⟩

variable [Gauge.MinkowskiLaws.{0,0}]

lemma profile_of_limits (ht : Tendsto t atTop atTop)
    (h : ∀ i < Fintype.card d, Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))) :
    A.Profile t α where
  times := ht
  tendsto := h
  mono := by
    intro i hi j hj hij
    refine le_of_tendsto_of_tendsto (h i hi) (h j hj) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (A.minimum_mono (t n) hi hj hij) hn
  sum := by
    obtain ⟨C,hC⟩ := A.minsum
    refine tendsto_nhds_unique (slope_ordinate h) (slope_congr ht (slope_linear ht _) C ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact hC _ hn

lemma profile (A : TestSystem S d) (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α, A.Profile (t ∘ φ) α := by
  obtain ⟨C,_,hC⟩ := A.minimum_linear
  let f (n : ℕ) (i : Fin (Fintype.card d)) := A.minimum (t n) i.val / t n
  have hbd : ∀ᶠ n in atTop, f n ∈ Set.Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < t n := zero_lt_one.trans_le hn
    have hi (i) : |f n i| ≤ C := by
      unfold f
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact hC _ hn _ i.isLt
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  obtain ⟨α,_,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq' hbd.frequently
  refine ⟨φ,hφ,fun i => if hi : i < Fintype.card d then α ⟨i,hi⟩ else 0,
    profile_of_limits (ht.comp hφ.tendsto_atTop) (fun i hi => ?_)⟩
  rw [dite_eq_left hi]
  exact tendsto_pi_nhds.mp h ⟨i,hi⟩

lemma exists_profile (A : TestSystem S d) : ∃ t α, A.Profile t α := by
  obtain ⟨_,_,α,h⟩ := A.profile tendsto_natCast_atTop_atTop
  exact ⟨_,α,h⟩

lemma HasLimits.profile (h : A.HasLimits γ) (ht : Tendsto t atTop atTop) :
    A.Profile t γ :=
  profile_of_limits ht fun i hi => (h i hi).comp ht

lemma HasLimits.mono (h : A.HasLimits γ) :
    MonotoneOn γ (Set.Iio (Fintype.card d)) :=
  (h.profile tendsto_natCast_atTop_atTop).mono

lemma limit_of_profiles {a : ℝ} {i} (hi : i < Fintype.card d)
    (h : ∀ t α, A.Profile t α → α i = a) :
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨φ,_,α,hα⟩ := A.profile ht
  rw [← h _ _ hα]
  exact ⟨φ,hα.tendsto i hi⟩

lemma converges_of_profile_le
    (h : ∀ t u α β, A.Profile t α → A.Profile u β →
      ∀ i < Fintype.card d, α i ≤ β i) :
    A.Converges := by
  obtain ⟨t,α,hα⟩ := A.exists_profile
  exact ⟨α,fun i hi => limit_of_profiles hi fun _ _ hβ =>
    le_antisymm (h _ _ _ _ hβ hα i hi) (h _ _ _ _ hα hβ i hi)⟩

lemma divergence (A : TestSystem S d) (h : ¬ A.Converges) :
    ∃ (t u : ℕ → ℝ) (α β : ℕ → ℝ) (k : ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k := by
  by_contra hc
  apply h
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β)
      {i} (hi : i ≤ Fintype.card d) : ordinate β i ≤ ordinate α i := by
    refine ordinate_le hq.mono (fun k hv => ?_) hi
    by_cases hz : k = 0
    · simp [hz]
    by_cases hn : k = Fintype.card d
    · rw [hn, hp.sum, hq.sum]
    exact le_of_not_gt fun hlt => hc ⟨t,u,α,β,k,hp,hq,Nat.pos_of_ne_zero hz,
      lt_of_le_of_ne hv.1 hn, (hv.2.resolve_left hz).resolve_left hn, hlt⟩
  exact converges_of_profile_le fun _ _ _ _ hp hq _ hi =>
    (ordinate_injective (fun k hk => le_antisymm (hle hq hp hk) (hle hp hq hk)) hi).le

/-! ## Data points -/

variable {U : Submodule K (d → K)}

lemma Profile.le_restrict (h : A.Profile t α)
    (hr : (A.restrict U).Profile t β) {i} (hi : i < finrank K U) :
    α i ≤ β i := by
  obtain ⟨C,hC⟩ := A.minimum_le_restrict U
  refine slope_le h.times (h.tendsto i (hi.trans_le (dim_le U)))
    (hr.tendsto i (by rwa [Fintype.card_fin])) C ?_
  filter_upwards [h.times.eventually (eventually_ge_atTop 0)] with n hn
  exact hC _ hn i hi

lemma Profile.le_cost (h : A.Profile t α) (U : Submodule K (d → K)) :
    ordinate α (finrank K U) ≤ A.cost U := by
  obtain ⟨φ,hφ,β,hr⟩ := (A.restrict U).profile h.times
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  exact Finset.sum_le_sum fun _ hi =>
    (h.comp hφ.tendsto_atTop).le_restrict hr (Finset.mem_range.mp hi)

lemma Profile.first_bound (h : A.Profile t α) (U : Submodule K (d → K))
    (hu : 0 < finrank K U) :
    α 0 ≤ A.cost U / finrank K U := by
  rw [le_div_iff₀' (by exact_mod_cast hu : (0:ℝ) < finrank K U)]
  have he : (∑ _i ∈ Finset.range (finrank K U), α 0) =
      (finrank K U : ℝ) * α 0 := by simp
  rw [← he]
  refine le_trans ?_ (h.le_cost U)
  refine Finset.sum_le_sum fun i hi => h.mono (show 0 < _ from hu.trans_le (dim_le U))
    (show i < _ from (Finset.mem_range.mp hi).trans_le (dim_le U)) (Nat.zero_le i)

lemma HasLimits.le_cost (h : A.HasLimits γ) (U : Submodule K (d → K)) :
    ordinate γ (finrank K U) ≤ A.cost U :=
  (h.profile tendsto_natCast_atTop_atTop).le_cost U

lemma HasLimits.restrict (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) :
    (A.restrict U).HasLimits γ := by
  intro i hi
  refine limit_of_profiles hi fun t β hr => ?_
  have he : ordinate γ (finrank K U) = ordinate β (finrank K U) := by
    rw [← hu, ← cost_restrict, ← hr.sum, Fintype.card_fin]
  apply Eq.symm
  rw [Fintype.card_fin] at hi
  exact (Finset.sum_eq_sum_iff_of_le
    (fun j hj => (h.profile hr.times).le_restrict hr (Finset.mem_range.mp hj))).mp
    he i (Finset.mem_range.mpr hi)

end TestSystem

lemma room_before {n : ℕ} {γ : ℕ → ℝ} {s : ℝ} (h : ∀ i < n, γ i < s) :
    ∃ a < s, ∀ i < n, γ i < a := by
  obtain ⟨u,hu,hu'⟩ := gap_after (fun i => -γ i) n (-s)
  obtain ⟨b,hb,hbu⟩ := exists_between hu
  exact ⟨-b, neg_lt.mp hb, fun i hi =>
    lt_neg.mpr (hbu.trans_le (hu' i hi (neg_lt_neg (h i hi))))⟩

lemma eventually_below_nat {X : Type*} {l : Filter X} {p : X → ℕ → Prop} {n : ℕ}
    (h : ∀ i < n, ∀ᶠ x in l, p x i) :
    ∀ᶠ x in l, ∀ i < n, p x i :=
  (eventually_all_finite (p := fun i x => p x i) (Set.finite_Iio n)).mpr h

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t : ℕ → ℝ} {α γ : ℕ → ℝ}
  {U : Submodule K (d → K)} {s : ℝ}
  [Gauge.MinkowskiLaws.{0,0}]

lemma HasLimits.full (h : A.HasLimits γ) (hs : ∀ i < Fintype.card d, γ i < s) :
    ∀ᶠ t in atTop, A.low t (s * t) = ⊤ := by
  have : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i < s * t :=
    eventually_below_nat fun i hi => slope_lt_eventually tendsto_id (h i hi) (hs i hi)
  exact this.mono fun t ht => A.low_top t (fun i hi => (ht i hi).le)

lemma HasLimits.le_low (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) (hs : ∀ i < finrank K U, γ i < s) :
    ∀ᶠ t in atTop, U ≤ A.low t (s * t) := by
  obtain ⟨a,ha,hlt⟩ := room_before hs
  have hf := (h.restrict hu).full (s := a) (by rwa [Fintype.card_fin])
  filter_upwards [hf, (A.pulls_incl U).eventually_map_low ha] with t he hm
  rwa [he, Submodule.map_top, range_incl] at hm

/-! ## Dimensions for stable hulls -/

lemma StableHull.profile_cut (hu : A.StableHull s U)
    (h : A.Profile t α) {i} (hi : i < Fintype.card d) :
    α i ≤ s ↔ i < finrank K U := by
  constructor
  · intro hs
    obtain ⟨δ,hδ,he⟩ := hu.upper
    have hlt := hs.trans_lt (lt_add_of_pos_right _ hδ)
    obtain ⟨n,hn,hn'⟩ :=
      ((slope_lt_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually he)).exists
    exact ((A.minimum_le_iff _ hi).mp hn.le).trans_le (Submodule.finrank_mono hn')
  · intro hiu
    by_contra! hc
    obtain ⟨a,hsa,hlt⟩ := exists_between hc
    obtain ⟨n,hn,hn'⟩ :=
      ((lt_slope_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually (hu.lower a hsa))).exists
    exact hn.not_ge (A.minimum_le _ (hiu.trans_le (Submodule.finrank_mono hn')))

lemma converges_of_stable (h : ∀ s, ∃ U, A.StableHull s U) : A.Converges := by
  refine converges_of_profile_le fun _ _ _ β hp hq i hi => ?_
  obtain ⟨U,hu⟩ := h (β i)
  exact (hu.profile_cut hp hi).mpr ((hu.profile_cut hq hi).mp le_rfl)

lemma StableHull.cut (hu : A.StableHull s U)
    (h : A.HasLimits γ) {i} (hi : i < Fintype.card d) :
    γ i ≤ s ↔ i < finrank K U :=
  hu.profile_cut (h.profile tendsto_natCast_atTop_atTop) hi

lemma StableHull.dim (hu : A.StableHull s U) (h : A.HasLimits γ) :
    finrank K U = numSlopesLE (Fintype.card d) γ s :=
  ((numSlopesLE_eq_iff h.mono (dim_le U)).mpr (fun _ hi => hu.cut h hi)).symm

lemma StableHull.cost (hu : A.StableHull s U) (h : A.HasLimits γ) :
    A.cost U = ordinate γ (finrank K U) := by
  refine le_antisymm ?_ (h.le_cost U)
  obtain ⟨t,β,hr⟩ := (A.restrict U).exists_profile
  obtain ⟨δ,hδ,he⟩ := hu.upper
  obtain ⟨C,hC⟩ := A.restrict_minimum_le U
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hid := hi.trans_le (dim_le U)
  refine slope_le hr.times (hr.tendsto i (by rwa [Fintype.card_fin]))
    ((h.profile hr.times).tendsto i hid) C ?_
  have hlt := ((hu.cut h hid).mpr hi).trans_lt (lt_add_of_pos_right s hδ)
  apply hr.times.eventually (p := fun t => (A.restrict U).minimum t i ≤ A.minimum t i + C)
  filter_upwards [he, slope_lt_eventually tendsto_id (h i hid) hlt] with r he hlt
  exact hC r i hid ((A.low_mono r hlt.le).trans he)

lemma StableHull.score_eq (hu : A.StableHull s U) (h : A.HasLimits γ) :
    score A.cost s U = posSum γ (Fintype.card d) s := by
  rw [score, hu.cost h, hu.dim h, posSum_eq h.mono]

lemma StableHull.face (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasFace A.cost γ s U where
  dim_eq := hu.dim h
  score_eq := hu.score_eq h
  le W := (score_le_posSum (h.le_cost W) s).trans_eq (hu.score_eq h).symm
  greatest {W} he := by
    obtain ⟨hc,hγ,_⟩ := of_score_eq_posSum (h.le_cost W) (he.trans (hu.score_eq h))
    obtain ⟨δ,hδ,hup⟩ := hu.upper
    have hlo := h.le_low hc (fun i hi => (hγ i hi).trans_lt (lt_add_of_pos_right _ hδ))
    obtain ⟨_,hl,hr⟩ := (hlo.and hup).exists
    exact hl.trans hr

/-! ## Eventual constancy -/

omit [Gauge.MinkowskiLaws.{0,0}] in
private lemma constant_chain {X : Type*} (F : ℝ → X) {T : ℝ}
    (step : ∀ u v, T ≤ u → u ≤ v → v ≤ u + 1 → F v = F u) :
    ∀ᶠ t in atTop, F t = F T := by
  have he (n : ℕ) : F (T + n) = F T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ _ (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (le_add_of_nonneg_right zero_le_one) le_rfl).trans ih
  filter_upwards [eventually_ge_atTop T] with t ht
  let n := ⌊t - T⌋₊
  refine (step (T + n) t (le_add_of_nonneg_right (Nat.cast_nonneg n)) ?_ ?_).trans (he n)
  · rw [← le_sub_iff_add_le']
    exact Nat.floor_le (sub_nonneg.mpr ht)
  · rw [add_assoc, ← sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le

omit [Gauge.MinkowskiLaws.{0,0}] in
lemma low_constant (A : TestSystem S d) {a b : ℝ} {g : ℕ} (hab : a < b)
    (ha : ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = g)
    (hb : ∀ᶠ t in atTop, finrank K (A.low t (b*t)) = g) :
    ∃ U, ∀ᶠ t in atTop, A.low t (a*t) = U := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ha.and (hb.and (eventually_add_lt_slope hab (|a| + C))))
  have eq (u v) (hu : T ≤ u) (huv : u ≤ v) (hv : v ≤ u + 1) :
      A.low v (a*v) = A.low u (b*u) := by
    refine Submodule.eq_of_le_of_finrank_eq (low_le fun x _ hx => mem_low ?_)
      ((hT v (hu.trans huv)).1.trans (hT u hu).2.1.symm)
    have huv' : |u - v| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have hv' : a*v ≤ a*u + |a| := by
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr huv)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    apply (h u v x).trans
    refine (add_le_add (hx.trans hv') (mul_le_of_le_one_right hC huv')).trans ?_
    rw [add_assoc]
    exact (hT u hu).2.2.le
  refine ⟨_, constant_chain (fun t => A.low t (a*t)) (T := T) (fun u v hu huv hv => ?_)⟩
  exact (eq u v hu huv hv).trans
    (eq u u hu le_rfl (le_add_of_nonneg_right zero_le_one)).symm
lemma HasLimits.cut_dim (h : A.HasLimits γ) {a} (ha : s < a)
    (hgap : ∀ i < Fintype.card d, s < γ i → a < γ i) :
    ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = numSlopesLE (Fintype.card d) γ s := by
  have he : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i ≤ a*t ↔ γ i ≤ s := by
    refine eventually_below_nat fun i hi => ?_
    rcases le_or_gt (γ i) s with hle|hgt
    · filter_upwards [slope_lt_eventually tendsto_id (h i hi) (hle.trans_lt ha)] with t ht
      exact iff_of_true ht.le hle
    · filter_upwards [lt_slope_eventually tendsto_id (h i hi) (hgap i hi hgt)] with t ht
      exact iff_of_false ht.not_ge hgt.not_ge
  filter_upwards [he] with t ht
  exact ((numSlopesLE_eq_iff h.mono (dim_le _)).mpr fun i hi =>
    (ht i hi).symm.trans (A.minimum_le_iff t hi)).symm

lemma HasLimits.stable (h : A.HasLimits γ) (s : ℝ) : ∃ U, A.StableHull s U := by
  obtain ⟨u,hsu,hgap⟩ := gap_after γ (Fintype.card d) s
  obtain ⟨b,hsb,hbu⟩ := exists_between hsu
  obtain ⟨a,hsa,hab⟩ := exists_between hsb
  have hd (c : ℝ) (hc : s < c) (hcu : c < u) :=
    h.cut_dim hc (fun i hi hlt => hcu.trans_le (hgap i hi hlt))
  have ha := hd a hsa (hab.trans hbu)
  obtain ⟨U,hu⟩ := A.low_constant hab ha (hd b hsb hbu)
  refine ⟨U,stableHull_of_agrees hsa fun c hc => ?_⟩
  filter_upwards [hu, ha, hd c hc.1 (hc.2.trans_lt (hab.trans hbu)),
    eventually_ge_atTop (0:ℝ)] with t hu ha hc' ht
  exact (Submodule.eq_of_le_of_finrank_eq
    (A.low_mono t (mul_le_mul_of_nonneg_right hc.2 ht)) (hc'.trans ha.symm)).trans hu

lemma converges_iff_stable (A : TestSystem S d) :
    A.Converges ↔ ∀ s, ∃ U, A.StableHull s U :=
  ⟨fun ⟨_,h⟩ => h.stable, converges_of_stable⟩

lemma Converges.stableHull (h : A.Converges) (s : ℝ) :
    ∃ U, IsLargest A.cost s U ∧ A.StableHull s U := by
  obtain ⟨γ,h⟩ := h
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,(hu.face h).toIsLargest,hu⟩

lemma Converges.retract [Fintype e] {B : TestSystem S e}
    (h : B.Converges)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.Converges := by
  refine converges_of_stable fun s => ?_
  obtain ⟨U,hu⟩ := B.converges_iff_stable.mp h s
  exact ⟨_,hu.retract f g hr hf hg⟩

/-! ## The polygon conclusions -/

lemma StableHull.span (hu : A.StableHull s U) :
    ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
      Submodule.span K (b '' {i | i.val < finrank K U}) = U := by
  obtain ⟨a,ha,h⟩ := hu.agrees
  filter_upwards [h a ⟨ha,le_rfl⟩] with t ht b hb
  rw [← ht]
  refine Eq.trans ?_ (hb.low (a*t)).symm
  have he : {i : Fin (Fintype.card d) | i.val < finrank K (A.low t (a*t))} =
      {i | A.minimum t i.val ≤ a*t} :=
    Set.ext fun i => (A.minimum_le_iff t i.isLt).symm
  rw [he]

lemma StableHull.unique_cost (hu : A.StableHull s U) (h : A.HasLimits γ)
    (W : Submodule K (d → K)) (hd : finrank K W = finrank K U)
    (hc : A.cost W = ordinate γ (finrank K U)) :
    W = U := by
  refine Submodule.eq_of_le_of_finrank_eq ((hu.face h).greatest ?_) hd
  rw [score, score, hd, hc, hu.cost h]

lemma HasLimits.polygon (h : A.HasLimits γ) : A.PolygonConclusions γ where
  mono := h.mono
  le := h.le_cost
  attains hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h⟩
  vertex hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h,hu.unique_cost h,hu.span⟩

lemma Converges.generic (h : A.Converges) : A.Generic := by
  intro t ht x hx hesc s hs
  have hdim : 0 < Fintype.card d := by
    obtain ⟨n,hn⟩ := hx.exists
    contrapose! hn
    exact funext fun i => False.elim (hn.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  obtain ⟨U,hu,hull⟩ := h.stableHull s
  have hproper : U ≠ ⊤ := by
    intro he
    have hle := hu.le ⊥
    rw [he, score, finrank_bot, cost_bot, score, finrank_top,
      finrank_fintype_fun_eq_card, Nat.cast_zero, mul_zero, sub_zero, sub_nonneg] at hle
    rw [lt_div_iff₀ (by exact_mod_cast hdim : (0:ℝ) < Fintype.card d)] at hs
    exact hs.not_ge hle
  obtain ⟨δ,hδ,hup⟩ := hull.upper
  filter_upwards [ht.eventually hup, ht.eventually (eventually_gt_atTop 0),
    hesc U hproper] with n hup ht' hn
  rw [le_div_iff₀ ht']
  exact le_of_not_gt fun hlt => hn (hup (mem_low (hlt.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) ht'.le))))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
