module

public import OAI.NumberTheory.Langlands.WireSys.Sample
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Optimization with replicas

A bounded-above supermodular objective on samples has a maximizing sequence
satisfying the replica Cauchy test, by secondary maximization of average rank.
If it is also upper semicontinuous for attainment limits and the system has
attainment, there is a greatest maximizer, given by an ordinary cut.

See Paper 2 fc:C:uniform; minimizing replica distance is one application.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

namespace Sample

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

/-- Objective for maximization on samples. May restrict the domain. -/
structure Objective (S : WireSys C) (X : C) where
  dom : Set (S.Sample X)
  val : S.Sample X → ℝ
  nonempty : dom.Nonempty
  bdd : BddAbove (val '' dom)
  join_mem : ∀ ⦃a b⦄, a ∈ dom → b ∈ dom → join a b ∈ dom
  meet_mem : ∀ ⦃a b⦄, a ∈ dom → b ∈ dom → meet a b ∈ dom
  supermod : ∀ ⦃a b⦄, a ∈ dom → b ∈ dom →
    val a + val b ≤ val (join a b) + val (meet a b)

namespace Objective
variable (f : Objective S X)

/-- Upper semicontinuity at attainment. -/
def Closed : Prop :=
  ∀ ⦃a : ℕ → S.Sample X⦄ ⦃x r⦄, (∀ n, a n ∈ f.dom) → Converges a x →
    Tendsto (fun n => f.val (a n)) atTop (𝓝 r) →
    bare x ∈ f.dom ∧ r ≤ f.val (bare x)

/-- Optimal value. -/
def opt : ℝ := sSup (f.val '' f.dom)

theorem le_opt {a} (ha : a ∈ f.dom) : f.val a ≤ f.opt := le_csSup f.bdd ⟨a, ha, rfl⟩

theorem join_loss {a b} (ha : a ∈ f.dom) (hb : b ∈ f.dom) :
    f.opt - f.val (a.join b) ≤ (f.opt - f.val a) + (f.opt - f.val b) := by
  linarith [f.supermod ha hb, f.le_opt (f.meet_mem ha hb)]

/-- Lower bounds on rank compatible with values arbitrarily close to optimal. -/
def high : Set ℝ :=
  {k | ∀ ε : ℝ, 0 < ε → ∃ a ∈ f.dom, f.opt - ε < f.val a ∧ k ≤ a.avg}

/-- Asymptotic secondary optimum. -/
def highRank : ℝ := sSup f.high

theorem zero_mem_high : 0 ∈ f.high := by
  intro ε hε
  have h : f.opt - ε < f.opt := sub_lt_self _ hε
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_lt_of_lt_csSup (f.nonempty.image f.val) h
  exact ⟨a, ha, h, a.avg_nonneg⟩

theorem le_highRank {k} (h : k ∈ f.high) : k ≤ f.highRank := by
  refine le_csSup ⟨S.mass X, ?_⟩ h
  intro z hz
  obtain ⟨a, -, -, ha⟩ := hz 1 zero_lt_one
  exact ha.trans a.avg_le

theorem avg_le_highRank {a} (ha : a ∈ f.dom) (h : f.opt ≤ f.val a) :
    a.avg ≤ f.highRank :=
  f.le_highRank fun _ he => ⟨a, ha, (sub_lt_self _ he).trans_le h, le_rfl⟩

theorem high_lower {ε} (he : 0 < ε) :
    ∃ a ∈ f.dom, f.opt - ε < f.val a ∧ f.highRank - ε < a.avg := by
  obtain ⟨k, hk, h⟩ := exists_lt_of_lt_csSup ⟨_, f.zero_mem_high⟩
    (sub_lt_self f.highRank he)
  obtain ⟨a, ha, v, r⟩ := hk ε he
  exact ⟨a, ha, v, h.trans_le r⟩

theorem high_upper {ε} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ f.dom, f.opt - δ < f.val a → a.avg < f.highRank + ε := by
  by_contra! h
  exact (lt_add_of_pos_right f.highRank he).not_ge (f.le_highRank h)

/-- A joint near-optimizer of value and secondary objective. -/
def Near (a : S.Sample X) (ε : ℝ) : Prop :=
  a ∈ f.dom ∧ f.opt - ε < f.val a ∧ f.highRank - ε < a.avg

theorem near_mono {a ε δ} (h : ε ≤ δ) (ha : f.Near a ε) : f.Near a δ :=
  ⟨ha.1, (sub_le_sub_left h _).trans_lt ha.2.1, (sub_le_sub_left h _).trans_lt ha.2.2⟩

/-- Joint near-optimizers have small diameter, even for replica comparison. -/
theorem small_D {ε} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃a b⦄, f.Near a δ → f.Near b δ → a.D b < ε := by
  have he' : 0 < ε / 4 := div_pos he (by norm_num)
  obtain ⟨d, hd, high⟩ := f.high_upper he'
  refine ⟨min (d / 2) (ε / 4), lt_min (half_pos hd) he', ?_⟩
  intro a b ha hb
  have h : f.opt - d < f.val (a.join b) := by
    linarith only [f.join_loss ha.1 hb.1, (f.near_mono (min_le_left ..) ha).2.1,
      (f.near_mono (min_le_left ..) hb).2.1]
  rw [D_eq_avg]
  linarith only [high _ (f.join_mem ha.1 hb.1) h,
    (f.near_mono (min_le_right ..) ha).2.2, (f.near_mono (min_le_right ..) hb).2.2]

theorem exists_maximizing :
    ∃ a : ℕ → S.Sample X, (∀ n, a n ∈ f.dom) ∧ IsCauchy a ∧
      Tendsto (fun n => f.val (a n)) atTop (𝓝 f.opt) ∧
      Tendsto (fun n => (a n).avg) atTop (𝓝 f.highRank) := by
  obtain ⟨ε, -, he, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have (n : ℕ) : ∃ a, f.Near a (ε n) := f.high_lower (he n)
  choose a ha using this
  have near {δ} (hd : 0 < δ) : ∀ᶠ n in atTop, f.Near (a n) δ :=
    (lim.eventually (ge_mem_nhds hd)).mono fun n h => f.near_mono h (ha n)
  refine ⟨a, fun n => (ha n).1, ⟨Metric.tendsto_nhds.mpr ?_⟩,
    Metric.tendsto_nhds.mpr ?_, Metric.tendsto_nhds.mpr ?_⟩
  · intro t ht
    obtain ⟨δ, hd, h⟩ := f.small_D ht
    refine ((fst_top.eventually (near hd)).and (snd_top.eventually (near hd))).mono ?_
    rintro n ⟨h₁, h₂⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (D_nonneg ..)]
    exact h h₁ h₂
  · intro t ht
    refine (near ht).mono fun n h => ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [h.2.1, ht, f.le_opt h.1]
  · intro t ht
    obtain ⟨δ, hd, hi⟩ := f.high_upper ht
    refine ((near ht).and (near hd)).mono fun n h => ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [h.1.2.2, hi _ h.2.1 h.2.2.1]

/-- Existence of greatest maximizer, including comparison with spectator maximizers. -/
theorem exists_greatest_of_sequential (hs : S.Sequential) (hf : f.Closed) :
    ∃ x : S.pred X, bare x ∈ f.dom ∧ f.val (bare x) = f.opt ∧ rk x = f.highRank ∧
      ∀ a ∈ f.dom, f.opt ≤ f.val a → a.p ≤ S.ten.cyl a.Y x := by
  obtain ⟨a, ha, c, v, r⟩ := f.exists_maximizing
  obtain ⟨x, hx⟩ := hs c
  obtain ⟨m, k⟩ := hf ha hx v
  have e := tendsto_nhds_unique hx.tendsto_avg r
  refine ⟨x, m, le_antisymm (f.le_opt m) k, e, fun b hb ub => ?_⟩
  apply b.le_cyl_of_join_bare x
  rw [bare_avg, e]
  exact f.avg_le_highRank (f.join_mem m hb) (by linarith only [k, ub, f.join_loss m hb])

theorem exists_greatest [S.Attained] (hf : f.Closed) :
    ∃ x : S.pred X, bare x ∈ f.dom ∧ f.val (bare x) = f.opt ∧ rk x = f.highRank ∧
      ∀ a ∈ f.dom, f.opt ≤ f.val a → a.p ≤ S.ten.cyl a.Y x :=
  f.exists_greatest_of_sequential S.sequential hf

end Objective

/-- Convenient form of greatest maximizer for an unrestricted objective. -/
theorem exists_greatest_maximizer (hs : S.Sequential) (v : S.Sample X → ℝ)
    (bdd : BddAbove (Set.range v))
    (supermod : ∀ a b, v a + v b ≤ v (join a b) + v (meet a b))
    (usc : ∀ ⦃a : ℕ → S.Sample X⦄ ⦃x r⦄, Converges a x →
      Tendsto (fun n => v (a n)) atTop (𝓝 r) → r ≤ v (bare x)) :
    ∃ x : S.pred X, (∀ a, v a ≤ v (bare x)) ∧
      ∀ a, v (bare x) ≤ v a → a.p ≤ S.ten.cyl a.Y x := by
  let f : Objective S X := {
    dom := Set.univ
    val := v
    nonempty := Set.univ_nonempty
    bdd := by rwa [Set.image_univ]
    join_mem := fun _ _ _ _ => trivial
    meet_mem := fun _ _ _ _ => trivial
    supermod := fun a b _ _ => supermod a b }
  obtain ⟨x, -, opt, -, k⟩ := f.exists_greatest_of_sequential hs
    (fun _ _ _ _ h v => ⟨trivial, usc h v⟩)
  exact ⟨x, fun _ => (f.le_opt trivial).trans opt.ge,
    fun a h => k a trivial (opt.ge.trans h)⟩

end Sample
end OAI.NumberTheory.Langlands.WireSys

end

/-!
## Uniform attainment estimate from the replica sequence test (P2 fc:C:uniform)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
open Sample

theorem Sample.Converges.tendsto_D {a : ℕ → S.Sample X} {x : S.pred X}
    (ha : Converges a x) (b : S.Sample X) :
    Tendsto (fun n => b.D (a n)) atTop (𝓝 (b.err x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ha.tendsto
  intro n
  rw [Real.dist_eq, D_comm]
  exact D_sub_err_le ..

theorem Sequential.attained (hs : S.Sequential) : S.Attained where
  toComplete := hs.complete
  descend {X Y} h p := by
    let b : S.Sample X := ⟨Y, h, p⟩
    have hw : ∃ x, b.err x ≤ b.D b := by
      obtain ⟨x, hx, -⟩ := exists_greatest_maximizer hs (fun a => - b.D a)
        (by exact ⟨0, by rintro _ ⟨a, rfl⟩; exact neg_nonpos.mpr (D_nonneg ..)⟩)
        (fun a c => by linarith [D_submod b a c])
        (fun _ _ _ ha lim => by
          rw [D_bare]
          exact (tendsto_nhds_unique lim (ha.tendsto_D b).neg).le)
      exact ⟨x, D_bare b x ▸ neg_le_neg_iff.mp (hx b)⟩
    obtain ⟨x, hx⟩ := hw
    exact ⟨x, (b.err_le_D_iff x).mp hx⟩

theorem attained_iff_sequential : S.Attained ↔ S.Sequential :=
  ⟨fun _ => S.sequential, Sequential.attained⟩

/-- Version with normalized spectator mass. -/
theorem attained_of_normalized (hm : ∀ r : ℝ, 0 < r → ∃ Y, S.mass Y = r)
    (h : ∀ (X) (a : ℕ → S.Sample X), (∀ n, S.mass (a n).Y = 1) →
      IsCauchy a → ∃ x, Converges a x) :
    S.Attained := by
  rw [attained_iff_sequential]
  intro X a ha
  choose Y hY using fun n => hm _ (inv_pos.mpr (a n).pos)
  have hp n : 0 < S.mass (Y n) := (hY n).symm ▸ inv_pos.mpr (a n).pos
  let b n := (a n).append (hp n)
  have hb n : S.mass (b n).Y = 1 := by
    dsimp only [b, append]
    rw [mass_tensor, hY, mul_inv_cancel₀ (a n).pos.ne']
  obtain ⟨x, hx⟩ := h X b hb ⟨by simpa only [b, append_D, D_append] using ha.tendsto⟩
  exact ⟨x, ⟨by simpa only [b, append_err] using hx.tendsto⟩⟩

end OAI.NumberTheory.Langlands.WireSys
