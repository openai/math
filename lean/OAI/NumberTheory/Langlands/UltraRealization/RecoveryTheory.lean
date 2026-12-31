module

public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryMetric
public import OAI.NumberTheory.Langlands.UltraRealization.Ultra
public import OAI.NumberTheory.Langlands.Concave.MoreauSlope
public import OAI.NumberTheory.Langlands.Concave.ConcaveSame
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Consequences of recovery

Ability to vary representatives, lift scores on the finite domain and
lift slope bounds. Pair consequences including recovery at proximal outputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraRealization

open Filter
open scoped Topology

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable {R : UltraRealization U X Y} {x y : X} {u v : ∀ i, Y i}

variable {g : ∀ i, Concave (Y i)} {c : ι → ℝ} {t r : ℝ}

variable (R g c) in
/-- Value of the envelope, scaled and recentered. -/
def env (t : ℝ) (i : ι) (y : Y i) : ℝ :=
  R.scale i ^ 2 * (g i).M t y - c i

variable [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]

lemma env_eq (ht : 0 < t) (i : ι) (z : Y i) :
    R.env g c t i z = R.value g c i ((g i).prox t z) -
      (R.scale i * dist z ((g i).prox t z)) ^ 2 / (2 * t) := by
  unfold env value
  rw [Concave.M_eq _ ht]
  ring

omit [∀ i, CompleteSpace (Y i)] in
lemma le_env (ht : 0 < t) {i : ι} (z : Y i) {w : Y i} (hw : w ∈ (g i).dom) :
    R.value g c i w - (R.scale i * dist z w) ^ 2 / (2 * t) ≤ R.env g c t i z := by
  unfold env value
  linear_combination (R.scale i) ^ 2 * (g i).le_M ht z hw

lemma env_gap (ht : 0 < t) {i : ι} (z : Y i) {w : Y i} (hw : w ∈ (g i).dom) :
    R.value g c i w - (R.scale i * dist z w) ^ 2 / (2 * t) +
      (R.scale i * dist ((g i).prox t z) w) ^ 2 / (2 * t) ≤ R.env g c t i z := by
  unfold env value
  linear_combination (R.scale i) ^ 2 * (g i).gap ht z hw

lemma env_change (ht : 0 < t) {i : ι} (z w : Y i) :
    R.env g c t i w - R.env g c t i z ≤
      R.scale i * dist z ((g i).prox t z) / t * (R.scale i * dist z w) := by
  unfold env
  linear_combination (R.scale i) ^ 2 * (g i).M_space_le ht z w

variable {f : Concave X}

lemma Recovers.realizes_prox (h : R.Recovers f g c) (hu : R.Realizes u x) (ht : 0 < t) :
    R.Realizes (fun i => (g i).prox t (u i)) (f.prox t x) :=
  (h.prox x ht).iff.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => mul_nonneg (R.pos i).le dist_nonneg)
    (fun i => mul_le_mul_of_nonneg_left ((g i).dist_prox ht ..) (R.pos i).le)

lemma Recovers.tendsto_env (h : R.Recovers f g c) (hu : R.Realizes u x) (ht : 0 < t) :
    Tendsto (fun i => R.env g c t i (u i)) U.f (𝓝 (f.M t x)) := by
  have h0 : Tendsto (fun i => R.env g c t i (R.rep x i)) U.f (𝓝 (f.M t x)) := h.M x ht
  have lb := h0.sub (((hu.tendsto_dist (h.realizes_prox hu ht)).div_const t).mul hu)
  have ub := h0.add ((((R.realizes_rep x).tendsto_dist (h.prox x ht)).div_const t).mul
    (hu.iff.mp (R.realizes_rep x)))
  rw [mul_zero, sub_zero] at lb
  rw [mul_zero, add_zero] at ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lb ub (fun i => ?_) (fun i => ?_)
  · exact sub_le_comm.mp (env_change ht ..)
  · exact sub_le_iff_le_add'.mp (env_change ht ..)

lemma Recovers.tendsto_M (h : R.Recovers f g c) (hu : R.Realizes u x) (ht : 0 < t) :
    Tendsto (fun i => R.scale i ^ 2 * (g i).M t (u i) - c i) U.f (𝓝 (f.M t x)) :=
  h.tendsto_env hu ht

variable [CAT0 X] [CompleteSpace X]

lemma Recovers.upper (h : R.Recovers f g c) (hu : R.Realizes u x)
    {a : ι → ℝ} (ha : Tendsto a U.f (𝓝 r))
    (hw : ∀ᶠ i in U.f, u i ∈ (g i).dom ∧ a i ≤ R.value g c i (u i)) :
    x ∈ f.dom ∧ r ≤ f x := by
  refine f.recover fun t ht => le_of_tendsto_of_tendsto ha (h.tendsto_env hu ht) ?_
  filter_upwards [hw] with i hi
  exact hi.2.trans (by simpa using le_env (R := R) (c := c) ht (u i) hi.1)

lemma Recovers.eventually_lt (h : R.Recovers f g c) (hu : R.Realizes u x) (hr : f x < r) :
    ∀ᶠ i in U.f, u i ∈ (g i).dom → R.value g c i (u i) < r := by
  by_contra hn
  have ht := Ultrafilter.eventually_not.mpr hn
  push Not at ht
  exact hr.not_ge (h.upper hu tendsto_const_nhds ht).2

/-- Lift with convergence at a point of finiteness. -/
structure Lifts (R : UltraRealization U X Y) (f : Concave X) (g : ∀ i, Concave (Y i))
    (c : ι → ℝ) (u : ∀ i, Y i) (x : X) : Prop where
  realizes : R.Realizes u x
  fin : x ∈ f.dom
  mem : ∀ᶠ i in U.f, u i ∈ (g i).dom
  tendsto : Tendsto (fun i => R.value g c i (u i)) U.f (𝓝 (f x))

lemma Recovers.lifts (h : R.Recovers f g c) (hu : R.Realizes u x)
    (hm : ∀ᶠ i in U.f, u i ∈ (g i).dom) (hx : x ∈ f.dom)
    (hl : ∀ r < f x, ∀ᶠ i in U.f, r < R.value g c i (u i)) :
    R.Lifts f g c u x :=
  ⟨hu, hx, hm, tendsto_order.mpr ⟨hl, fun _ hr => hm.mp (h.eventually_lt hu hr)⟩⟩

lemma Recovers.lifts_prox (h : R.Recovers f g c) (hu : R.Realizes u x) (ht : 0 < t) :
    R.Lifts f g c (fun i => (g i).prox t (u i)) (f.prox t x) := by
  have hp := h.realizes_prox hu ht
  refine ⟨hp, f.prox_mem ht x, .of_forall fun i => (g i).prox_mem ht _, ?_⟩
  have hh := (h.tendsto_env hu ht).add (((hu.tendsto_dist hp).pow 2).div_const (2 * t))
  simpa only [env_eq ht, f.M_eq ht, sub_add_cancel] using hh

lemma Recovers.slopeLe (h : R.Recovers f g c) (hu : R.Realizes u x)
    {b : ι → ℝ} (hb : Tendsto (fun i => R.scale i * b i) U.f (𝓝 r))
    (hs : ∀ᶠ i in U.f, (g i).SlopeLe (u i) (b i)) : f.SlopeLe x r := by
  refine Concave.slopeLe_iff.mpr fun t ht => le_of_tendsto_of_tendsto
    ((hu.tendsto_dist (h.realizes_prox hu ht)).div_const t) hb ?_
  filter_upwards [hs] with i hi
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hi.speed_le ht) (R.pos i).le

lemma Recovers.lifts_of_slopeLe (h : R.Recovers f g c) (hu : R.Realizes u x)
    {b : ι → ℝ} (hb : Tendsto (fun i => R.scale i * b i) U.f (𝓝 r))
    (hs : ∀ᶠ i in U.f, (g i).SlopeLe (u i) (b i)) : R.Lifts f g c u x := by
  have hx := (h.slopeLe hu hb hs).mem
  refine h.lifts hu (hs.mono fun i hi => hi.mem) hx (fun a ha => ?_)
  have ht := (f.tendsto_M_zero hx).sub
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (r ^ 2)).div_const 2)
  rw [zero_mul, zero_div, sub_zero] at ht
  obtain ⟨t, ht, ht'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (lt_mem_nhds ha))).exists
  change 0 < t at ht
  have hlow := (h.tendsto_env hu ht).sub (((hb.pow 2).const_mul t).div_const 2)
  filter_upwards [hs, hlow.eventually (lt_mem_nhds ht')] with i hi li
  refine lt_of_lt_of_le li ?_
  unfold value env
  linear_combination (R.scale i) ^ 2 * hi.M_le ht

/-- With countable incompleteness we can lift points with recovery of values;
also, when regular, with recovery of (scaled) slopes, stated using upper bounds. -/
lemma Recovers.exists_lift_slope [U.CI] (h : R.Recovers f g c) (hx : x ∈ f.dom) :
    ∃ u, R.Lifts f g c u x ∧
      (f.Regular x → ∃ b : ι → ℝ, (∀ᶠ i in U.f, (g i).SlopeLe (u i) (b i)) ∧
        Tendsto (fun i => R.scale i * b i) U.f (𝓝 (f.ascSlope x))) := by
  obtain ⟨t, -, ht, ht0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let u n i := (g i).prox (t n) (R.rep x i)
  let p n := f.prox (t n) x
  let b n i := dist (R.rep x i) (u n i) / t n
  have diag (n) : ∀ᶠ i in U.f,
      dist (R.scale i * dist (u n i) (R.rep x i)) (dist (p n) x) < t n ∧
      dist (R.value g c i (u n i)) (f (p n)) < t n ∧
      dist (R.scale i * b n i) (dist x (p n) / t n) < t n := by
    have h0 := R.realizes_rep x
    have hn := h.lifts_prox h0 (ht n)
    refine (Metric.tendsto_nhds.mp (hn.realizes.tendsto_dist h0) _ (ht n)).and
      ((Metric.tendsto_nhds.mp hn.tendsto _ (ht n)).and ?_)
    simp only [b, ← mul_div_assoc]
    exact Metric.tendsto_nhds.mp ((h0.tendsto_dist hn.realizes).div_const _) _ (ht n)

  obtain ⟨n, hn, hd⟩ := U.diagonal diag
  have ht' := ht0.comp hn
  have ht'' : Tendsto (t ∘ n) U.f (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht', .of_forall fun _ => ht _⟩
  have tr {a : ℝ} {u v : ι → ℝ} (hu : Tendsto u U.f (𝓝 a))
      (hv : ∀ᶠ i in U.f, dist (v i) (u i) < t (n i)) : Tendsto v U.f (𝓝 a) := by
    refine hu.congr_dist (squeeze_zero' (.of_forall fun i => dist_nonneg) ?_ ht')
    exact hv.mono fun i hi => (dist_comm _ _).trans_le hi.le
  refine ⟨fun i => u (n i) i,
    ⟨?_, hx, .of_forall (fun i => (g i).prox_mem (ht (n i)) _), ?_⟩, ?_⟩
  · exact tr (tendsto_iff_dist_tendsto_zero.mp ((f.tendsto_prox_zero hx).comp ht''))
      (hd.mono fun i hi => (hi _ le_rfl).1)
  · exact tr ((f.tendsto_val_prox_zero hx).comp ht'') (hd.mono fun i hi => (hi _ le_rfl).2.1)
  · intro hr
    refine ⟨fun i => b (n i) i, .of_forall (fun i => (g i).slopeLe_prox (ht (n i)) _), ?_⟩
    exact tr (hr.tendsto_speed.comp ht'') (hd.mono fun i hi => (hi _ le_rfl).2.2)

lemma Recovers.exists_lift [U.CI] (h : R.Recovers f g c) (hx : x ∈ f.dom) :
    ∃ u, R.Lifts f g c u x :=
  let ⟨u, hu, _⟩ := h.exists_lift_slope hx
  ⟨u, hu⟩

variable {D : DegreePair X} {E : ∀ i, DegreePair (Y i)} {ch cv : ι → ℝ} {a b : ℝ}

/-- Simultaneous lift. -/
structure LiftsPair (R : UltraRealization U X Y) (D : DegreePair X)
    (E : ∀ i, DegreePair (Y i)) (ch cv : ι → ℝ) (u : ∀ i, Y i) (x : X) : Prop where
  h : R.Lifts D.h (fun i => (E i).h) ch u x
  v : R.Lifts D.v (fun i => (E i).v) cv u x

omit [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)] in
lemma LiftsPair.mix (hu : R.LiftsPair D E ch cv u x) (ha : 0 < a) (hb : 0 < b) :
    R.Lifts (D.mix a b) (fun i => (E i).mix a b) (fun i => a * ch i + b * cv i) u x := by
  refine ⟨hu.h.realizes, ⟨hu.h.fin, hu.v.fin⟩, hu.h.mem.and hu.v.mem, ?_⟩
  simp only [value_mix ha hb, DegreePair.mix_apply _ ha hb]
  exact (hu.h.tendsto.const_mul _).add (hu.v.tendsto.const_mul _)

lemma RecoversPair.lifts_of_mix (h : R.RecoversPair D E ch cv) (ha : 0 < a) (hb : 0 < b)
    (hu : R.Lifts (D.mix a b) (fun i => (E i).mix a b) (fun i => a * ch i + b * cv i) u x) :
    R.LiftsPair D E ch cv u x := by
  have ht := hu.tendsto
  simp only [value_mix ha hb, DegreePair.mix_apply _ ha hb] at ht
  have hh : R.Lifts D.h (fun i => (E i).h) ch u x := by
    refine h.h.lifts hu.realizes (hu.mem.mono fun i hi => hi.1) hu.fin.1 fun r hr => ?_
    have H : D.v x < (a * D.h x + b * D.v x - a * r) / b :=
      (lt_div_iff₀ hb).mpr (by linarith [mul_lt_mul_of_pos_left hr ha])
    obtain ⟨s, hs, hs'⟩ := exists_between H
    have lt : a * r + b * s < _ := add_comm .. |>.trans_lt <|
      lt_sub_iff_add_lt.mp ((lt_div_iff₀' hb).mp hs')
    filter_upwards [ht.eventually (lt_mem_nhds lt), h.v.eventually_lt hu.realizes hs, hu.mem]
      with i li vi mi
    exact lt_of_mul_lt_mul_left (by linarith [mul_lt_mul_of_pos_left (vi mi.2) hb]) ha.le

  refine ⟨hh, hu.realizes, hu.fin.2, hu.mem.mono (fun i hi => hi.2), ?_⟩
  simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hb.ne'] using
    (ht.sub (hh.tendsto.const_mul a)).div_const b

lemma RecoversPair.exists_lift [U.CI] (h : R.RecoversPair D E ch cv) (hx : x ∈ D.dom) :
    ∃ u, R.LiftsPair D E ch cv u x :=
  let ⟨u, hu⟩ := (h.mix zero_lt_one zero_lt_one).exists_lift hx
  ⟨u, h.lifts_of_mix zero_lt_one zero_lt_one hu⟩

lemma RecoversPair.lifts_mix_prox (h : R.RecoversPair D E ch cv) (ha : 0 < a) (hb : 0 < b)
    (hu : R.Realizes u x) (ht : 0 < t) :
    R.LiftsPair D E ch cv (fun i => ((E i).mix a b).prox t (u i)) ((D.mix a b).prox t x) :=
  h.lifts_of_mix ha hb ((h.mix ha hb).lifts_prox hu ht)

omit [CAT0 X] [CompleteSpace X]

lemma RecoversPair.tendsto_surplus (h : R.RecoversPair D E ch cv) (ha : 0 < a) (hb : 0 < b)
    (hu : R.Realizes u x) :
    Tendsto (fun i => R.scale i ^ 2 * (E i).surplus a b (u i)) U.f (𝓝 (D.surplus a b x)) := by
  refine ((((h.mix ha hb).tendsto_M hu zero_lt_one).sub ((h.h.tendsto_M hu ha).const_mul a)).sub
    ((h.v.tendsto_M hu hb).const_mul b)).congr fun i => ?_
  unfold DegreePair.surplus
  ring

lemma RecoversPair.hasReserve (h : R.RecoversPair D E ch cv) {χ : ι → ℝ}
    (ht : Tendsto (fun i => R.scale i ^ 2 * χ i) U.f (𝓝 r))
    (hχ : ∀ᶠ i in U.f, (E i).HasReserve (χ i)) : D.HasReserve r := by
  intro a b ha hb x
  refine le_of_tendsto_of_tendsto (ht.const_mul (a * b))
    (h.tendsto_surplus ha hb (R.realizes_rep x))
    (hχ.mono fun i hi => ?_)
  dsimp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi ha hb _) (sq_nonneg _)

lemma RecoversPair.hasError (h : R.RecoversPair D E ch cv) {A : ι → ℝ}
    (ht : Tendsto (fun i => R.scale i ^ 2 * A i) U.f (𝓝 r))
    (he : ∀ᶠ i in U.f, (E i).HasError (A i)) : D.HasError r := by
  intro a b ha hb x
  refine le_of_tendsto_of_tendsto (ht.mul_const ((a + b) ^ 2)).neg
    (h.tendsto_surplus ha hb (R.realizes_rep x)) (he.mono fun i hi => ?_)
  dsimp
  rw [mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (hi ha hb _) (sq_nonneg _)

omit [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]

lemma Recovers.same (h : R.Recovers f g c) {f' : Concave X} (hf : f.Same f') :
    R.Recovers f' g c where
  M x _ ht := hf.M _ _ ▸ h.M x ht
  prox x _ ht := hf.prox _ _ ▸ h.prox x ht

lemma Recovers.same_stage (h : R.Recovers f g c) {g' : ∀ i, Concave (Y i)}
    (hg : ∀ᶠ i in U.f, (g i).Same (g' i)) : R.Recovers f g' c where
  M x t ht := (h.M x ht).congr' (hg.mono fun i hi => by rw [hi.M])
  prox x t ht := (h.prox x ht).congr (hg.mono fun i hi => hi.prox ..)

end OAI.NumberTheory.Langlands.UltraRealization
