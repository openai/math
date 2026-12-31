module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module

/-!
# Local concavity and a gluing test

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {D : Set V}

def Test (f : V → ℝ) (x v : V) : Prop :=
  ∃ᶠ t : ℝ in 𝓝[>] 0, f (x + t • v) + f (x - t • v) ≤ 2 * f x

/-- Local to global. -/
lemma tent (conv : Convex ℝ D) (cont : ContinuousOn f D)
    (test : ∀ x ∈ D, ∀ v, Test f x v) :
    ConcaveOn ℝ D f := by
  refine ⟨conv, ?_⟩
  intro a ha b hb u v hu hv huv
  let x (t : ℝ) := (1 - t) • a + t • b
  have hx : MapsTo x (Icc 0 1) D :=
    fun t ht => conv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let g t := f (x t) - ((1 - t) * f a + t * f b)
  have cg : ContinuousOn g (Icc 0 1) :=
    (cont.comp' (by unfold x; fun_prop) hx).sub (by fun_prop)
  obtain rfl : u = 1 - v := by linarith
  rw [smul_eq_mul, smul_eq_mul]
  apply sub_nonneg.mp
  change 0 ≤ g v
  by_contra! h
  have gv : v ∈ Icc (0 : ℝ) 1 := ⟨hv, sub_nonneg.mp hu⟩
  let ε := -g v
  have hp : 0 < ε := neg_pos.mpr h
  let p t := g t + ε * (t * (1 - t))
  obtain ⟨t, ht, low⟩ := isCompact_Icc.exists_isMinOn ⟨v, gv⟩
    (show ContinuousOn p (Icc 0 1) from cg.add (by fun_prop))
  have neg : p t < 0 := by
    apply lt_of_le_of_lt (low gv)
    have hm := mul_lt_mul_of_pos_left (show v * (1 - v) < 1 by nlinarith [sq_nonneg (v-1/2)]) hp
    unfold p ε at *; linarith
  have t0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; simp [p,g,x] at neg)
  have t1 : t < 1 := ht.2.lt_of_ne (by rintro rfl; simp [p,g,x] at neg)
  obtain ⟨r, hr, rp, small⟩ := ((test _ (hx ht) (b - a)).and_eventually
    (Ioo_mem_nhdsGT (lt_min t0 (sub_pos.mpr t1)))).exists
  rw [lt_min_iff] at small
  rw [show x t + r • (b - a) = x (t + r) by unfold x; module,
      show x t - r • (b - a) = x (t - r) by unfold x; module] at hr
  have hplus : p t ≤ p (t + r) := low ⟨by linarith, by linarith⟩
  have hminus : p t ≤ p (t - r) := low ⟨by linarith, by linarith⟩
  unfold p g at hplus hminus
  linarith only [hplus, hminus, hr, mul_pos hp (mul_pos rp rp)]

def PeakedAt (D : Set V) (f : V → ℝ) (x : V) : Prop :=
  ∀ ⦃z⦄, z ∈ D → ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → u + v = 1 →
    u * f x + v * f z ≤ f (u • x + v • z)

lemma pull_peaks {y z : V} (h : PeakedAt D f y) (hz : z ∈ D) :
    f y + f z ≤ 2 * f ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z) := by
  have := h hz (u := 2⁻¹) (v := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
  linarith

lemma blend {x v : V} {u : ℝ} (conv : Convex ℝ D)
    (hx : x ∈ D) (hp : PeakedAt D f x) (hv : x + v ∈ D) (hu : u ∈ Icc (0 : ℝ) 1) :
    x + u • v ∈ D ∧ (1-u) * f x + u * f (x + v) ≤ f (x + u • v) := by
  rw [show x + u • v = (1-u) • x + u • (x+v) by module]
  exact ⟨conv hx hv (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel ..),
    hp hv (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel ..)⟩

private lemma penalize {g : ℝ → ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt g s ∧ P s) :
    ∃ s K, P s ∧ ∀ᶠ r in 𝓝 (0 : ℝ), P (s + r) ∧ P (s - r) ∧
      2 * g s ≤ g (s + r) + g (s - r) + K * r^2 := by
  obtain ⟨a, ha, ball⟩ := Metric.eventually_nhds_iff.mp h
  have band s (hs : s ∈ Icc (-(a/2)) (a/2)) : ContinuousAt g s ∧ P s :=
    ball (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have half : 0 < (a/2)^2 := pow_pos (half_pos ha) _
  obtain ⟨K, hK⟩ := exists_gt (max ((g 0 - g (-(a/2))) / (a/2)^2)
    ((g 0 - g (a/2)) / (a/2)^2))
  rw [max_lt_iff, div_lt_iff₀ half, div_lt_iff₀ half] at hK
  have con : ContinuousOn g (Icc (-(a/2)) (a/2)) :=
    fun s hs => (band s hs).1.continuousWithinAt
  have zero : (0 : ℝ) ∈ Icc (-(a/2)) (a/2) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, low⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero⟩
    (con.add (show ContinuousOn (fun t => K * t^2) _ by fun_prop))
  have m (t) (ht : t ∈ Icc (-(a/2)) (a/2)) :
      g s + K * s^2 ≤ g t + K * t^2 := low ht
  have mz := m 0 zero
  have lo := hs.1.lt_of_ne (by rintro rfl; linarith [hK.1])
  have hi := hs.2.lt_of_ne (by rintro rfl; linarith [hK.2])
  refine ⟨s, 2*K, (band _ hs).2, ?_⟩
  have plus : Tendsto (s + ·) (𝓝 (0 : ℝ)) (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have minus : Tendsto (s - ·) (𝓝 (0 : ℝ)) (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  filter_upwards [plus.eventually_mem (Icc_mem_nhds lo hi),
    minus.eventually_mem (Icc_mem_nhds lo hi)] with r p q
  exact ⟨(band _ p).2, (band _ q).2, by linarith only [m _ p, m _ q]⟩

/-- Hinge gluing test for a potential `f`.

Suppose at a putative fold, in direction `v`, local midpoint concavity
is only known for a "normal part" `w`. Along the line tangent to `v - w`,
assume the same test, and concavity comparing any point there with any
other point in the domain. (E.g. concavity in two closed half-spaces.)
Then actual midpoint concavity in direction `v`.
-/
lemma tack (conv : Convex ℝ D) (op : IsOpen D) (cont : ContinuousOn f D)
    {x v w : V} (hx : x ∈ D) (ha : x + v ∈ D) (hb : x - v ∈ D)
    (tangent : ∀ s : ℝ, x + s • (v - w) ∈ D →
      PeakedAt D f (x + s • (v - w)) ∧ Test f (x + s • (v - w)) w) :
    f (x + v) + f (x - v) ≤ 2 * f x := by
  by_contra! failure
  let y (s : ℝ) := x + s • (v - w)
  let gap s := f (y s + v) + f (y s - v) - 2 * f (y s)
  have ty : Continuous y := by unfold y; fun_prop
  have y0 : y 0 ∈ D := by simpa [y]
  have a0 : y 0 + v ∈ D := by simpa [y]
  have b0 : y 0 - v ∈ D := by simpa [y]
  have gap_cont : ContinuousAt gap 0 :=
    (((cont.continuousAt (op.mem_nhds a0)).comp (f := fun s => y s + v)
      (ty.continuousAt.add continuousAt_const)).add
      ((cont.continuousAt (op.mem_nhds b0)).comp (f := fun s => y s - v)
        (ty.continuousAt.sub continuousAt_const))).sub
      (continuousAt_const.mul ((cont.continuousAt (op.mem_nhds y0)).comp ty.continuousAt))
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (fun t => f (y t)) s ∧
      y s ∈ D ∧ y s + v ∈ D ∧ y s - v ∈ D ∧ 0 < gap s := by
    have pos0 : 0 < gap 0 := by simpa [gap, y] using failure
    filter_upwards [ty.continuousAt.eventually_mem (op.mem_nhds y0),
      (ty.continuousAt.add continuousAt_const).eventually_mem (op.mem_nhds a0),
      (ty.continuousAt.sub continuousAt_const).eventually_mem (op.mem_nhds b0),
      gap_cont.eventually_mem (Ioi_mem_nhds pos0)] with s hs a b pos
    exact ⟨(cont.continuousAt (op.mem_nhds hs)).comp ty.continuousAt, hs, a, b, pos⟩
  obtain ⟨s, K, ⟨hs, ha, hb, pos⟩, penalty⟩ := penalize near
  have dbl : Tendsto (fun r => 2 * r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds)
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), K * (2*r) < gap s :=
    (tendsto_const_nhds.mul dbl).eventually_mem (Iio_mem_nhds (by simpa using pos))
  obtain ⟨peak, test⟩ := tangent s hs
  obtain ⟨r, norm, rp, bound, hsmall, up, dn, cost⟩ :=
    (test.and_eventually ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((dbl.eventually_mem (Iio_mem_nhds zero_lt_one)).and
        (small.and (dbl.eventually penalty))))).exists
  change 0 < r at rp
  have u := mul_pos (show (0 : ℝ) < 2 by norm_num) rp
  have uv : 2*r ∈ Icc (0 : ℝ) 1 := ⟨u.le, le_of_lt bound⟩
  obtain ⟨a,ea⟩ := blend conv hs peak ha uv
  rw [sub_eq_add_neg] at hb
  obtain ⟨b,eb⟩ := blend conv hs peak hb uv
  have pa := pull_peaks (tangent _ dn.1).1 a
  have pb := pull_peaks (tangent _ up.1).1 b
  change f (y (s - 2*r)) + _ ≤ 2 * f ((2⁻¹ : ℝ) • y (s - 2*r) + _) at pa
  change f (y (s + 2*r)) + _ ≤ 2 * f ((2⁻¹ : ℝ) • y (s + 2*r) + _) at pb
  rw [show (2⁻¹ : ℝ) • y (s - 2*r) + (2⁻¹ : ℝ) • (y s + (2*r) • v) =
      y s + r • w by unfold y; module] at pa
  rw [show (2⁻¹ : ℝ) • y (s + 2*r) + (2⁻¹ : ℝ) • (y s + (2*r) • -v) =
      y s - r • w by unfold y; module] at pb
  have low := mul_lt_mul_of_pos_left hsmall u
  unfold gap at low
  rw [sub_eq_add_neg (y s)] at low
  change f (y s + r • w) + f (y s - r • w) ≤ 2 * f (y s) at norm
  linarith only [ea, eb, pa, pb, cost, norm, low]

lemma ray_both (x v : V) {P : V → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, P (x + t • v) ∧ P (x - t • v) := by
  have small : Tendsto (· • v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := v))
  have plus := (tendsto_const_nhds (x := x)).add small
  have minus := (tendsto_const_nhds (x := x)).sub small
  rw [add_zero] at plus
  rw [sub_zero] at minus
  exact (plus.eventually h).and (minus.eventually h)

lemma Test.neg {x v : V} (h : Test f x v) : Test f x (-v) :=
  h.mono fun _ he => by rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]; exact he

lemma Test.smul_pos {x v : V} (h : Test f x v) {a : ℝ} (ha : 0 < a) : Test f x (a • v) := by
  have t : Tendsto (· / a) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).div_const a)
    · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr ha
  intro failure
  apply h
  filter_upwards [t.eventually failure] with r hr
  simpa [smul_smul, ha.ne'] using hr

lemma Test.smul {x v : V} (h : Test f x v) (a : ℝ) : Test f x (a • v) := by
  rcases lt_trichotomy 0 a with p | rfl | n
  · exact h.smul_pos p
  · exact (Eventually.of_forall fun _ => by simp [two_mul]).frequently
  · simpa using (h.smul_pos (neg_pos.mpr n)).neg

/-- Concavity by gluing along a hyperplane. -/
lemma seam (conv : Convex ℝ D) (op : IsOpen D) (cont : ContinuousOn f D)
    (ℓ : V →ₗ[ℝ] ℝ) (cl : Continuous ℓ) (w : V) (hw : ℓ w = 1)
    (sides : ∀ ⦃y z⦄, y ∈ D → z ∈ D → ((0 ≤ ℓ y ∧ 0 ≤ ℓ z) ∨ (ℓ y ≤ 0 ∧ ℓ z ≤ 0)) →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * f y + b * f z ≤ f (a • y + b • z))
    (test : ∀ x ∈ D, ℓ x = 0 → Test f x w) :
    ConcaveOn ℝ D f := by
  apply tent conv cont
  intro x hx v
  apply Eventually.frequently
  have near := ray_both x v (P := fun z => z ∈ D) (op.mem_nhds hx)
  by_cases e : ℓ x = 0
  · filter_upwards [near] with t ht
    apply tack conv op cont (w := ℓ (t • v) • w) hx ht.1 ht.2
    intro s hs
    have zero : ℓ (x + s • (t • v - ℓ (t • v) • w)) = 0 := by
      simp [e, hw]
    refine ⟨?_, (test _ hs zero).smul _⟩
    intro z hz a b ha hb hab
    apply sides hs hz _ ha hb hab
    rw [zero]; simpa using le_total 0 (ℓ z)
  · have same : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (0 ≤ ℓ (x + t • v) ∧ 0 ≤ ℓ (x - t • v)) ∨
        (ℓ (x + t • v) ≤ 0 ∧ ℓ (x - t • v) ≤ 0) := by
      rcases lt_or_gt_of_ne e with h|h
      · exact (ray_both x v (cl.continuousAt.eventually_mem (Iic_mem_nhds h))).mono fun _ => Or.inr
      · exact (ray_both x v (cl.continuousAt.eventually_mem (Ici_mem_nhds h))).mono fun _ => Or.inl
    filter_upwards [near, same] with t ht h
    have a := sides ht.1 ht.2 h (a := 2⁻¹) (b := 2⁻¹)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (2⁻¹ : ℝ) • (x + t • v) + (2⁻¹ : ℝ) • (x - t • v) = x by module] at a
    linarith only [a]

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
