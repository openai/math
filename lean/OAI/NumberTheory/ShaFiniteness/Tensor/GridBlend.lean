module

public import OAI.NumberTheory.ShaFiniteness.Tensor.GridCenter

/-!
# Simultaneous approximation by blends

As for finite uniform distributions in `OAI.NumberTheory.HeckeWeil.AR.BaryRelation`,
use descent toward sample points to argue joint convex hull membership
of the centers. Here we include a linear penalty and then obtain a
common filter of good blends.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
namespace Tensor.Grids
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable {X : Type*} [Cat X] (u : Ultrafilter ℕ)
namespace Family
variable (a : Family X)

def error (t : Blend ℚ) := dist (a.center u) (t.eval a.f) ^ 2

/-- Expected error improvement in an interpolation step. -/
lemma step (t : Blend ℚ) (s : I) :
    ∃ L : ℕ → ℝ, Tendsto L ↑u
        (𝓝 ((1 - (s:ℝ)) * a.error u t + (s:ℝ)^2 * a.energy u (a.center u))) ∧
      ∀ n, avg n (fun q => a.error u (t.fork (.leaf q) s)) ≤ L n := by
  let x := t.eval a.f
  let z := a.center u
  let rhs := (1 - (s:ℝ)) * a.error u t
  let k := (1 - (s:ℝ)) * s
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr s.2.2) s.2.1
  refine ⟨fun n => rhs + s * avg n (a.cost z) - k * avg n (a.cost x) +
    k * (a.energy u x - a.energy u z), ?_, ?_⟩
  · have e : rhs + (s:ℝ)^2 * a.energy u z = rhs + s * a.energy u z -
        k * a.energy u x + k * (a.energy u x - a.energy u z) := by unfold k; ring
    rw [e]
    exact ((((a.tendsto _ _).const_mul _).const_add rhs).sub
      ((a.tendsto _ _).const_mul _)).add_const _
  · intro n
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hk (sub_nonneg.mpr (a.minimal u x)))
    have h : (fun q => a.error u (t.fork (.leaf q) s)) ≤
        (fun _ => rhs) + (s:ℝ) • a.cost z - k • a.cost x := by
      intro q
      have he := cn x (a.f q) s z
      rw [dist_comm z (a.f q), dist_comm x (a.f q)] at he
      exact he
    simpa [const] using mono n h

end Family

private lemma descent {c : Blend ℚ → ℝ} (D R : ℝ)
    (step : ∀ t (s : I), iInf c ≤ (1 - (s:ℝ)) * c t + s * R + (s:ℝ)^2 * D)
    {r : ℝ} (hr : R < r) :
    ∃ t, c t < r := by
  have := Nonempty.intro (Blend.leaf (0 : ℚ))
  obtain ⟨s,hs,hs'⟩ := exists_between
    (show 0 < min 1 ((r - R) / (|D| + 1)) by
      exact lt_min zero_lt_one (div_pos (by linarith) (by positivity)))
  obtain ⟨s1,h⟩ := lt_min_iff.mp hs'
  rw [lt_div_iff₀ (by positivity)] at h
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf c) (sq_pos_of_pos hs))
  have h' := step t ⟨s,hs.le,s1.le⟩
  change _ ≤ (1 - s) * _ + s * _ + s^2 * _ at h'
  refine ⟨t, lt_of_mul_lt_mul_left ?_ hs.le⟩
  linarith only [ht, h', mul_lt_mul_of_pos_left h hs,
    mul_le_mul_of_nonneg_left (le_abs_self D) (sq_nonneg s)]

private lemma cap {g : ℚ → ℝ} (hg : ∀ q, g q ≤ 1) (t : Blend ℚ) : t.avg g ≤ 1 := by
  induction t with
  | leaf => exact hg _
  | fork l r s hl hr =>
    rw [Blend.avg]
    nlinarith [s.2.1, s.2.2]

def loss (S : Finset (Family X)) (g : ℚ → ℝ) (k : ℝ) (t : Blend ℚ) :=
  (∑ a ∈ S, a.error u t) + k * (1 - t.avg g)

variable {u} {g : ℚ → ℝ}

private lemma small_loss (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g)
    (S : Finset (Family X)) {k : ℝ} (hk : 0 < k) :
    ∃ t, loss u S g k t < k/10 := by
  let c := loss u S g k
  let D := ∑ a ∈ S, a.energy u (a.center u)
  have bd : BddBelow (Set.range c) := by
    use 0
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (Finset.sum_nonneg (fun a _ => sq_nonneg _))
      (mul_nonneg hk.le (sub_nonneg.mpr (cap hg t)))
  refine descent (c := c) D (k * (2/21)) (fun t s => ?_) (by linarith)
  choose L Lt Lb using (fun a : Family X => a.step u t s)
  let B := k * ((1 - (s:ℝ)) * (1 - t.avg g) + s * (2/21))
  have tend : Tendsto (fun n => (∑ a ∈ S, L a n) + B) (u : Filter ℕ)
      (𝓝 ((1 - (s:ℝ)) * c t + s * (k * (2/21)) + (s:ℝ)^2 * D)) := by
    convert (tendsto_finsetSum S (fun a _ => Lt a)).add_const B using 2
    simp only [B, c, loss, D, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ge_of_tendsto tend ?_
  filter_upwards [high] with n hn
  refine (lower (fun q => ciInf_le bd (t.fork (.leaf q) s)) n).trans ?_
  have e : (fun q => c (t.fork (.leaf q) s)) =
      (∑ a ∈ S, fun q => a.error u (t.fork (.leaf q) s)) +
        k • ((fun _ => 1 - (1 - (s:ℝ)) * t.avg g) - (s:ℝ) • g) := by
    ext q
    simp only [c, loss, Blend.avg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, map_add, map_sum, map_smul, map_sub, map_smul, const]
  refine add_le_add (Finset.sum_le_sum (fun a _ => Lb a n))
    (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hn s.2.1]

private lemma finite_approx (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g)
    (S : Finset (Family X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Blend ℚ, 9/10 ≤ t.avg g ∧ ∀ a ∈ S, dist (t.eval a.f) (a.center u) < ε := by
  have h := sq_pos_of_pos hε
  obtain ⟨t,ht⟩ := small_loss hg high S h
  unfold loss at ht
  have nn (a : Family X) : 0 ≤ a.error u t := sq_nonneg _
  refine ⟨t, le_of_mul_le_mul_right ?_ h, fun a ha => ?_⟩
  · linarith [Finset.sum_nonneg (s := S) (fun a _ => nn a)]
  · rw [dist_comm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    change a.error u t < _
    linarith [Finset.single_le_sum (fun a _ => nn a) ha,
      mul_nonneg h.le (sub_nonneg.mpr (cap hg t))]

theorem blend_filter (X : Type*) [Cat X] (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g) :
    ∃ F : Filter (Blend ℚ), F.NeBot ∧ (∀ᶠ t in F, 9/10 ≤ t.avg g) ∧
      ∀ a : Family X, Tendsto (fun t => t.eval a.f) F (𝓝 (a.center u)) := by
  classical
  have := Nonempty.intro (Blend.leaf (0 : ℚ))
  choose! b hb hb' using
    (fun i : Finset (Family X) × ℝ => finite_approx hg high i.1 (ε := i.2))
  let F := (atTop : Filter (Finset (Family X))) ×ˢ (𝓝[>] (0 : ℝ))
  have pos : ∀ᶠ i in F, 0 < i.2 := tendsto_snd.eventually self_mem_nhdsWithin
  refine ⟨F.map b, inferInstance, eventually_map.mpr (pos.mono hb), fun a => ?_⟩
  refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_map.mpr ?_)
  filter_upwards [pos, tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)),
    tendsto_fst.eventually (eventually_ge_atTop {a})] with i hi hi' ha
  exact (hb' i hi a (ha (Finset.mem_singleton_self a))).trans hi'

end Tensor.Grids
end OAI.NumberTheory.ShaFiniteness
