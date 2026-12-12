module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BoundaryEstimates

/-!
# Interpolation of finite-valued data on the circle

First find a large compact part of each level set; the labeling by levels
is locally constant on the union. Choose data for fine evenly spaced sample
points, prioritizing nearby compact parts, and interpolate by chords.
-/

public section

noncomputable section

open Metric Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

local notation "𝔻" => ball (0:ℂ) 1
local notation "𝔻'" => closedBall (0:ℂ) 1
local notation "m" => OAI.Analysis.Harmonic.circleMeasure
local notation "R" => Ioo (0:ℝ) 1
local notation "topEdge" => 𝓝[<] (1:ℝ)

open scoped unitInterval
open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {X : Type*} [MetricSpace X]

lemma simple_iff (b : Circle → X) (h : (range b).Finite) :
    Simple b ↔ ∀ x : X, NullMeasurableSet (b ⁻¹' {x}) m := by
  borelize X
  refine ⟨fun hb _ => hb.meas.aemeasurable.nullMeasurable
    (measurableSet_singleton _), fun hb => ⟨h, ?_⟩⟩
  have := h.fintype
  have : NullMeasurable (rangeFactorization b) m := by
    apply measurable_to_countable'
    intro x
    change NullMeasurableSet ((rangeFactorization b) ⁻¹' {x}) m
    rw [show rangeFactorization b ⁻¹' {x} = b ⁻¹' {x.1} from Set.ext fun ζ =>
      show rangeFactorization b ζ = x ↔ _ from Subtype.ext_iff]
    exact hb _
  exact continuous_subtype_val.comp_aestronglyMeasurable this.aemeasurable.aestronglyMeasurable

lemma simple_post {D : Type*} {c : Circle → D} (h : (range c).Finite)
    (hc : ∀ d : D, NullMeasurableSet (c ⁻¹' {d}) m) (b : D → X) :
    Simple (b ∘ c) := by
  apply (simple_iff _ (range_comp b c ▸ h.image b)).mpr
  intro x
  have : (b ∘ c) ⁻¹' {x} = ⋃ d ∈ range c ∩ b ⁻¹' {x}, c ⁻¹' {d} := by ext; simp
  rw [this]
  exact NullMeasurableSet.biUnion (h.countable.mono inter_subset_left) (fun _ _ => hc _)

variable {b : Circle → X}

lemma Simple.fiber (hb : Simple b) (x : X) : NullMeasurableSet (b ⁻¹' {x}) m :=
  (simple_iff b hb.finite).mp hb x

lemma Simple.post (hb : Simple b) {Y : Type*} [MetricSpace Y] (f : X → Y) :
    Simple (fun ζ => f (b ζ)) :=
  simple_post hb.finite hb.fiber f

private lemma Simple.cores (hb : Simple b) {ε : ℝ} (he : 0 < ε) :
    ∃ K, IsCompact K ∧ circleMeasure.real Kᶜ ≤ ε ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ζ ∈ K, ∀ ξ ∈ K, dist ζ ξ < δ → b ζ = b ξ := by
  have := hb.finite.fintype
  let N : ℝ := Fintype.card (range b)
  have np : 0 < N := by unfold N; positivity
  let F (x : range b) := b ⁻¹' {x.1}
  have chooseCore x : ∃ s ⊆ F x, IsCompact s ∧ circleMeasure.real (F x \ s) ≤ ε/N := by
    obtain ⟨t, ht, tm, te⟩ := (hb.fiber x.1).exists_measurable_subset_ae_eq
    obtain ⟨s, hs, sc, hp⟩ := tm.exists_isCompact_sdiff_lt (measure_ne_top m _)
      (ENNReal.ofReal_pos.mpr (div_pos he np)).ne'
    refine ⟨s, hs.trans ht, sc, ?_⟩
    rw [measureReal_congr (te.symm.diff (EventuallyEq.refl _ s))]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hp.le)
  choose S sub compact small using chooseCore
  refine ⟨⋃ x, S x, isCompact_iUnion compact, ?_, ?_⟩
  · calc
      circleMeasure.real (⋃ x, S x)ᶜ ≤ circleMeasure.real (⋃ x, F x \ S x) := measureReal_mono fun ζ h =>
        mem_iUnion.mpr ⟨rangeFactorization b ζ, rfl, fun h' => h (mem_iUnion_of_mem _ h')⟩
      _ ≤ ∑ _x : range b, ε/N :=
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun x _ => small x))
      _ = ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_div_cancel₀ _ np.ne'
  let T := ⋃ x, ⋃ y : {y : range b // y ≠ x},
    (fun p : Circle × Circle => dist p.1 p.2) '' (S x ×ˢ S y.1)
  have ct : IsClosed T :=
    by
      apply IsCompact.isClosed
      exact isCompact_iUnion fun x => isCompact_iUnion fun y =>
        ((compact x).prod (compact y.1)).image (continuous_fst.dist continuous_snd)
  have z : 0 ∈ Tᶜ := by
    intro h
    obtain ⟨x, h⟩ := mem_iUnion.mp h
    obtain ⟨y, ⟨ζ, ξ⟩, ⟨hζ, hξ⟩, hd⟩ := mem_iUnion.mp h
    have h : ζ = ξ := dist_eq_zero.mp hd
    subst ξ
    exact y.2 (Subtype.ext ((show b ζ = _ from sub _ hξ).symm.trans (sub _ hζ)))
  obtain ⟨δ, d, hd⟩ := Metric.isOpen_iff.mp ct.isOpen_compl _ z
  refine ⟨δ, d, ?_⟩
  intro ζ hζ ξ hξ hn
  obtain ⟨x,hx⟩ := mem_iUnion.mp hζ
  obtain ⟨y,hy⟩ := mem_iUnion.mp hξ
  by_cases e : y = x
  · subst y; exact (show b ζ = _ from sub _ hx).trans (show b ξ = _ from sub _ hy).symm
  exact (hd (show dist ζ ξ ∈ _ by simpa using hn)
    (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨⟨y,e⟩, (ζ,ξ), ⟨hx,hy⟩, rfl⟩⟩)).elim

variable [Space X]

private def line (p : ℤ → X) (t : ℝ) : X :=
  chord (p ⌊t⌋) (p (⌊t⌋+1)) (projIcc 0 1 zero_le_one (t - ⌊t⌋))

private lemma line_grid (p : ℤ → X) (j : ℤ) {t : ℝ} (h : t ∈ Icc (j:ℝ) (j+1)) :
    line p t = chord (p j) (p (j+1)) (projIcc 0 1 zero_le_one (t-j)) := by
  rcases h.2.eq_or_lt with e|e
  · subst t
    rw [line, show ⌊(j:ℝ)+1⌋ = j+1 by simp]
    simp
  · rw [line, Int.floor_eq_iff.mpr ⟨h.1,e⟩]

private lemma line_cont (p : ℤ → X) : Continuous (line p) := by
  have each (j : ℤ) : ContinuousOn (line p) (Icc (j:ℝ) (j+1)) :=
    ContinuousOn.congr (by fun_prop) (fun _ => line_grid p j)
  rw [continuous_iff_continuousAt]
  intro t
  let j := ⌊t⌋
  have left : ContinuousOn (line p) (Icc ((j:ℝ)-1) j) := by simpa using each (j-1)
  have c := left.union_of_isClosed (each j) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by simp) (by simp)] at c
  exact c.continuousAt (Icc_mem_nhds ((sub_one_lt _).trans_le (Int.floor_le t)) (Int.lt_floor_add_one t))

local notation "cover" => AddCircle.homeomorphCircle (T := 1) one_ne_zero

private lemma cover_turn (t : ℝ) : cover t = turn t := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rfl

lemma turn_periodic : Function.Periodic turn 1 := by
  intro t
  rw [← cover_turn, ← cover_turn]
  simp

lemma turn_surj : Function.Surjective turn := by
  intro ζ
  obtain ⟨t, rfl⟩ := (cover).surjective ζ
  induction t using QuotientAddGroup.induction_on
  exact ⟨_, (cover_turn _).symm⟩

private lemma line_arc (n : ℕ) (p : ℤ → X) (hp : Function.Periodic p n) :
    ∃ c : C(Circle, X), ∀ t, c (turn t) = line p (t*n) := by
  have per : Function.Periodic (fun t : ℝ => line p (t*n)) 1 := by
    intro t
    dsimp only
    rw [add_mul, one_mul, line, Int.floor_add_natCast, hp, add_right_comm _ (n:ℤ) 1, hp,
      Int.cast_add, Int.cast_natCast, add_sub_add_right_eq_sub, line]
  have cl : Continuous per.lift := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((line_cont p).comp (continuous_id.mul continuous_const))
  refine ⟨⟨_, cl.comp (cover).symm.continuous⟩, fun t => ?_⟩
  change per.lift ((cover).symm _) = _
  rw [← cover_turn, Homeomorph.symm_apply_apply]
  rfl

private lemma line_polygon {s : Set X} {n : ℕ} (hn : 0 < n) {p : ℤ → X}
    (hp : ∀ j, p j ∈ s)
    {c : C(Circle, X)} (hc : ∀ t, c (turn t) = line p (t*n)) :
    Polygon s c := by
  refine ⟨n, hn, fun j => ⟨_, hp j, _, hp (j+1), fun t => ?_⟩⟩
  rw [hc, div_mul_cancel₀ _ (by positivity), line_grid _ j
      ⟨le_add_of_nonneg_right t.prop.1, add_le_add_right t.prop.2 _⟩,
    add_sub_cancel_left]
  simp

lemma uniform_turn : UniformContinuous turn := by
  have e : turn = cover ∘ (fun t : ℝ => (t : AddCircle (1:ℝ))) :=
    funext fun t => (cover_turn t).symm
  rw [e]
  exact (CompactSpace.uniformContinuous_of_continuous (cover).continuous).comp
    (uniformContinuous_of_continuousAt_zero (QuotientAddGroup.mk' _)
      (QuotientAddGroup.isQuotientMap_mk _).continuous.continuousAt)

lemma Simple.buoy (hb : Simple b) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set Circle, ∃ c : C(Circle,X),
      IsCompact K ∧ circleMeasure.real Kᶜ ≤ ε ∧ EqOn c b K ∧
      Polygon (range b) c ∧ (∀ ζ, c ζ ∈ chords (range b)) := by
  obtain ⟨K,kc,ks,δ,d,sep⟩ := hb.cores he
  have : ∀ ξ : Circle, ∃ x ∈ range b, ∀ ζ ∈ K, dist ξ ζ < δ/2 → x = b ζ := by
    intro ξ
    by_cases h : ∃ ζ ∈ K, dist ξ ζ < δ/2
    · obtain ⟨ζ,hζ,hd⟩ := h
      exact ⟨_, mem_range_self ζ, fun η hη dd => sep ζ hζ η hη
        ((dist_triangle ζ ξ η).trans_lt (by rw [dist_comm ζ]; linarith))⟩
    exact ⟨_, mem_range_self ξ, fun ζ hζ dd => (h ⟨ζ,hζ,dd⟩).elim⟩
  choose f fm near using this
  obtain ⟨η, hp, uc⟩ := Metric.uniformContinuous_iff.mp uniform_turn (δ/2) (by positivity)
  obtain ⟨n, hn, he'⟩ : ∃ n : ℕ, 0 < n ∧ 1 / (n:ℝ) < η := by
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt hp
    exact ⟨l+1, Nat.succ_pos _, by simpa using hl⟩
  have np : 0 < (n:ℝ) := by positivity
  let p (j : ℤ) := f (turn (j/n))
  have pm (j) : p j ∈ range b := fm _
  obtain ⟨c, hc⟩ := line_arc n p (by
    intro j
    unfold p
    rw [Int.cast_add, Int.cast_natCast, add_div, div_self np.ne', turn_periodic])
  refine ⟨K,c,kc,ks,?_,line_polygon hn pm hc,?_⟩
  · intro ζ hζ
    obtain ⟨t, rfl⟩ := turn_surj ζ
    have e (j : ℤ) (hj : |(j:ℝ) - t*n| ≤ 1) : p j = b (turn t) := by
      refine near _ _ hζ (uc (lt_of_le_of_lt ?_ he'))
      rw [Real.dist_eq, div_sub' np.ne', mul_comm _ t, abs_div, abs_of_pos np]
      gcongr
    have := Int.floor_le (t*n)
    have := Int.lt_floor_add_one (t*n)
    rw [hc, line, e, e]
    · simp
    · push_cast; rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · intro ζ
    obtain ⟨t, rfl⟩ := turn_surj ζ
    rw [hc, line]
    exact ⟨_, pm _, _, pm _, _, rfl⟩

lemma chords_sub (s : Set X) : s ⊆ chords s :=
  fun x hx => ⟨x,hx,x,hx,0,(chord_zero ..).symm⟩

lemma chords_compact {s : Set X} (hs : IsCompact s) : IsCompact (chords s) := by
  let f (p : X × X × I) := chord p.1 p.2.1 p.2.2
  have : chords s = f '' (s ×ˢ s ×ˢ univ) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,y,hy,t,rfl⟩
      exact ⟨(x,y,t), ⟨hx,hy,trivial⟩, rfl⟩
    · rintro _ ⟨⟨x,y,t⟩,⟨hx,hy,-⟩,rfl⟩
      exact ⟨_,hx,_,hy,t,rfl⟩
  rw [this]
  exact (hs.prod (hs.prod isCompact_univ)).image (by unfold f; fun_prop)

omit [Space X] in
lemma Simple.int_loop (hb : Simple b) (c : C(Circle,X)) :
    Integrable (fun ζ => dist (c ζ) (b ζ)) m := by
  obtain ⟨D, hD⟩ := isBounded_iff.mp ((isCompact_range c.continuous).union hb.finite.isCompact).isBounded
  refine Integrable.of_bound (c.continuous.aestronglyMeasurable.dist hb.meas) D (.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hD (Or.inl (mem_range_self _)) (Or.inr (mem_range_self _))

omit [Space X] in
lemma Simple.mean_level (hb : Simple b) {c : ℕ → C(Circle,X)} {K : ℕ → Set Circle}
    (hK : ∀ n, IsCompact (K n)) (eq : ∀ n, EqOn (c n) b (K n))
    (t : Tendsto (fun n => circleMeasure.real (K n)ᶜ) atTop (𝓝 0))
    {s} (hs : Bornology.IsBounded s) (hc : ∀ n ζ, c n ζ ∈ s) :
    Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := isBounded_iff.mp (hs.union hb.finite.isCompact.isBounded)
  have tt := t.mul_const D
  rw [zero_mul] at tt
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => dist_nonneg)) (fun n => ?_) tt
  have hm := (hK n).measurableSet.compl
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  refine integral_mono (hb.int_loop _) ((integrable_const _).indicator hm) (fun ζ => ?_)
  change dist _ _ ≤ (K n)ᶜ.indicator _ ζ
  by_cases h : ζ ∈ K n
  · simp [eq n h, h]
  · rw [indicator_of_mem (mem_compl h)]
    exact hD (Or.inl (hc ..)) (Or.inr (mem_range_self _))

lemma Simple.signal (hb : Simple b) :
    ∃ c : ℕ → C(Circle, X), ∃ K : ℕ → Set Circle,
      (∀ n, IsCompact (K n) ∧ EqOn (c n) b (K n) ∧ Polygon (range b) (c n) ∧
        (∀ ζ, c n ζ ∈ chords (range b))) ∧
      Tendsto (fun n => circleMeasure.real (K n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0) := by
  choose K c kc ks eq pg mem using (fun n : ℕ => hb.buoy (ε := 1 / (n + 1 : ℝ)) (by positivity))
  have t := squeeze_zero (fun _ => measureReal_nonneg) ks tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨c, K, fun n => ⟨kc n, eq n, pg n, mem n⟩, t,
    hb.mean_level kc eq t (chords_compact hb.finite.isCompact).isBounded mem⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
