module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

/-!
# Borel packets in a flat

Complete the polyhedral representation of a BT flat to Borel masks
via bounded convergence. Only needs completeness for rank distance on intervals.

Paper 4 §§38,41.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal

open MeasureTheory Set Filter
open scoped Topology

variable {ι X : Type*} [Fintype ι] [Lattice X] [Ranked X] [BT X]

/-- Joint spectrum with polyhedral representation. Slopes observed
with a minus sign. -/
structure Stereo (F : (ι → ℝ) → X) where
  μ : Measure (ι → ℝ)
  finite : IsFiniteMeasure μ
  compact : ∃ K, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K
  core : ((ι → ℝ) → ℝ) → X → Prop
  plane (u) : core (fun x => -(u ⬝ᵥ x)) (F u)
  roll {f a} : core f a → ∀ s, core (fun x => f x + s) (shift a s)
  sup {f g a b} : core f a → core g b → core (f ⊔ g) (a ⊔ b)
  inf {f g a b} : core f a → core g b → core (f ⊓ g) (a ⊓ b)
  continuous {f a} : core f a → Continuous f
  rk_eq {f a} : core f a → rk a = rk (F 0) + ∫ x, f x ∂μ

attribute [instance] Stereo.finite

namespace Stereo

attribute [local instance low] Ranked.metricSpace

variable {F : (ι → ℝ) → X} (S : Stereo F)

/-- Observation after bounded convergence. -/
inductive Reads : ((ι → ℝ) → ℝ) → X → Prop
| base {f a} : S.core f a → Reads f a
| lim {f a} {g : ℕ → (ι → ℝ) → ℝ} {b : ℕ → X} (step : ∀ n, Reads (g n) (b n))
    (bd : ∃ C, ∀ᵐ x ∂S.μ, ∀ n, |g n x| ≤ C)
    (conv : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (tendsto : Tendsto b atTop (𝓝 a)) : Reads f a

variable {S} {f g : (ι → ℝ) → ℝ} {a b : X}

namespace Reads

theorem measurable (h : S.Reads f a) : Measurable f := by
  induction h with
  | base h => exact (S.continuous h).measurable
  | lim _ _ conv _ ih =>
    exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr conv)

theorem bdd (h : S.Reads f a) : ∃ C, ∀ᵐ x ∂S.μ, |f x| ≤ C := by
  cases h with
  | base h =>
    obtain ⟨K, Kc, hK⟩ := S.compact
    obtain ⟨C, hC⟩ := (Kc.image (S.continuous h).abs).bddAbove
    exact ⟨C, hK.mono fun x hx => hC (mem_image_of_mem _ hx)⟩
  | lim _ bd conv _ =>
    obtain ⟨C, hC⟩ := bd
    exact ⟨C, hC.mono fun x hx => le_of_tendsto ((conv x).abs) (Eventually.of_forall hx)⟩

theorem integrable (h : S.Reads f a) : Integrable f S.μ := by
  obtain ⟨C, hC⟩ := h.bdd
  exact (integrable_const C).mono' h.measurable.aestronglyMeasurable hC

theorem rk_eq (h : S.Reads f a) : rk a = rk (F 0) + ∫ x, f x ∂S.μ := by
  induction h with
  | base h => exact S.rk_eq h
  | lim step bd conv ht ih =>
    obtain ⟨C, hC⟩ := bd
    refine tendsto_nhds_unique ((continuous_rk.tendsto _).comp ht) ?_
    simp only [Function.comp_def, ih]
    exact tendsto_const_nhds.add (tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (step n).integrable.1) (integrable_const _)
      (fun n => hC.mono fun _ hx => hx n)
      (Eventually.of_forall conv))

theorem roll (h : S.Reads f a) (s : ℝ) :
    S.Reads (fun x => f x + s) (shift a s) := by
  induction h with
  | base h => exact .base (S.roll h _)
  | lim step bd conv ht ih =>
    have hi : Isometry (fun a : X => shift a s) :=
      Isometry.of_dist_eq fun x y => by simp [dist_eq_rdist]
    refine .lim ih ?_ (fun x => (conv x).add_const _) ((hi.continuous.tendsto _).comp ht)
    obtain ⟨C, hC⟩ := bd
    exact ⟨C + |s|, hC.mono fun _ hx n => (abs_add_le _ _).trans (add_le_add (hx n) le_rfl)⟩

theorem sup (h : S.Reads f a) (k : S.Reads g b) : S.Reads (f ⊔ g) (a ⊔ b) := by
  let := RankMetric.topologicalLattice X
  have ctl {r s c d : ℝ} (hr : |r| ≤ c) (hs : |s| ≤ d) : |max r s| ≤ max c d := by
    rcases max_choice r s with e|e
    · rw [e]; exact hr.trans (le_max_left ..)
    · rw [e]; exact hs.trans (le_max_right ..)
  induction h with
  | base h =>
    induction k with
    | base k => exact .base (S.sup h k)
    | lim step bd conv ht ih =>
      refine .lim ih ?_ (fun x => tendsto_const_nhds.max (conv x))
        ((continuous_sup.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht))
      obtain ⟨C, hC⟩ := (Reads.base h).bdd
      obtain ⟨D, hD⟩ := bd
      exact ⟨_, (hC.and hD).mono fun _ hx n => ctl hx.1 (hx.2 n)⟩
  | lim step bd conv ht ih =>
    refine .lim ih ?_ (fun x => (conv x).max tendsto_const_nhds)
      ((continuous_sup.tendsto _).comp (ht.prodMk_nhds tendsto_const_nhds))
    obtain ⟨C, hC⟩ := bd
    obtain ⟨D, hD⟩ := k.bdd
    exact ⟨_, (hC.and hD).mono fun _ hx n => ctl (hx.1 n) hx.2⟩

theorem inf (h : S.Reads f a) (k : S.Reads g b) : S.Reads (f ⊓ g) (a ⊓ b) := by
  let := RankMetric.topologicalLattice X
  have ctl {r s c d : ℝ} (hr : |r| ≤ c) (hs : |s| ≤ d) : |min r s| ≤ max c d := by
    rcases min_choice r s with e|e
    · rw [e]; exact hr.trans (le_max_left ..)
    · rw [e]; exact hs.trans (le_max_right ..)
  induction h with
  | base h =>
    induction k with
    | base k => exact .base (S.inf h k)
    | lim step bd conv ht ih =>
      refine .lim ih ?_ (fun x => tendsto_const_nhds.min (conv x))
        ((continuous_inf.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht))
      obtain ⟨C, hC⟩ := (Reads.base h).bdd
      obtain ⟨D, hD⟩ := bd
      exact ⟨_, (hC.and hD).mono fun _ hx n => ctl hx.1 (hx.2 n)⟩
  | lim step bd conv ht ih =>
    refine .lim ih ?_ (fun x => (conv x).min tendsto_const_nhds)
      ((continuous_inf.tendsto _).comp (ht.prodMk_nhds tendsto_const_nhds))
    obtain ⟨C, hC⟩ := bd
    obtain ⟨D, hD⟩ := k.bdd
    exact ⟨_, (hC.and hD).mono fun _ hx n => ctl (hx.1 n) hx.2⟩

theorem le_iff (h : S.Reads f a) (k : S.Reads g b) :
    a ≤ b ↔ ∀ᵐ x ∂S.μ, f x ≤ g x := by
  rw [← gap_eq_zero, gap_eq, (h.sup k).rk_eq, k.rk_eq, add_sub_add_left_eq_sub,
      ← integral_sub (h.sup k).integrable k.integrable]
  have n : ∀ x, 0 ≤ (f ⊔ g) x - g x :=
    fun x => sub_nonneg.mpr (le_max_right ..)
  rw [integral_eq_zero_iff_of_nonneg n ((h.sup k).integrable.sub k.integrable)]
  simp [EventuallyEq, sub_eq_zero]

theorem eq_iff (h : S.Reads f a) (k : S.Reads g b) :
    a = b ↔ ∀ᵐ x ∂S.μ, f x = g x := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, ← eventually_and]
  simp only [← le_antisymm_iff]

theorem unique (h : S.Reads f a) (k : S.Reads f b) : a = b :=
  (h.eq_iff k).mpr (.of_forall fun _ => rfl)

end Reads

variable (S)

theorem zero : S.Reads (fun _ => 0) (F 0) := by
  simpa using Reads.base (S.plane 0)

theorem flat (p : ℝ) : S.Reads (fun _ => p) (shift (F 0) p) := by
  simpa using S.zero.roll p

def Visible (f) := ∃ a, S.Reads f a

theorem visible_const (p : ℝ) : S.Visible (fun _ => p) := ⟨_, S.flat p⟩

theorem visible_aff (u : ι → ℝ) (p : ℝ) :
    S.Visible (fun x => u ⬝ᵥ x + p) := by
  refine ⟨shift (F (-u)) p, ?_⟩
  simpa only [neg_dotProduct, neg_neg] using (Reads.base (S.plane (-u))).roll p

variable {S}

lemma Visible.sup (h : S.Visible f) (k : S.Visible g) : S.Visible (f ⊔ g) := by
  rcases h with ⟨_, h⟩
  rcases k with ⟨_, k⟩
  exact ⟨_, h.sup k⟩

lemma Visible.inf (h : S.Visible f) (k : S.Visible g) : S.Visible (f ⊓ g) := by
  rcases h with ⟨_, h⟩
  rcases k with ⟨_, k⟩
  exact ⟨_, h.inf k⟩

variable [RankCC X]


lemma Visible.lim {g : ℕ → (ι → ℝ) → ℝ} {C : ℝ} (hg : ∀ n, S.Visible (g n))
    (hb : ∀ n x, |g n x| ≤ C)
    (hc : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : S.Visible f := by
  choose a ha using hg
  have key (h : ℕ × ℕ → X) (j : ℕ × ℕ → (ι → ℝ) → ℝ) (hh : ∀ n, S.Reads (j n) (h n))
      (hj : ∀ n x, |j n x| ≤ C)
      (hl : ∀ x, Tendsto (fun n => j n x) (atTop ×ˢ atTop) (𝓝 (f x))) :
      Tendsto (fun n => rk (h n)) (atTop ×ˢ atTop) (𝓝 (rk (F 0) + ∫ x, f x ∂S.μ)) := by
    simp_rw [(hh _).rk_eq]
    exact tendsto_const_nhds.add (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun n => (hh n).integrable.1)
      (.of_forall fun n => .of_forall fun x => hj n x)
      (integrable_const _) (.of_forall hl))
  have cs : CauchySeq a := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [dist_eq_rdist, rdist_eq]
    rw [← prod_atTop_atTop_eq, ← sub_self (rk (F 0) + ∫ x, f x ∂S.μ)]
    refine Tendsto.sub
      (key _ _ (fun n => (ha n.1).sup (ha n.2)) ?_ ?_)
      (key _ _ (fun n => (ha n.1).inf (ha n.2)) ?_ ?_)
    · intro n x
      simp only [Pi.sup_apply]
      rcases max_choice (g n.1 x) (g n.2 x) with e|e <;> rw [e] <;> exact hb ..
    · intro x
      rw [← max_self (f x)]
      exact ((hc x).comp tendsto_fst).max ((hc x).comp tendsto_snd)
    · intro n x
      simp only [Pi.inf_apply]
      rcases min_choice (g n.1 x) (g n.2 x) with e|e <;> rw [e] <;> exact hb ..
    · intro x
      rw [← min_self (f x)]
      exact ((hc x).comp tendsto_fst).min ((hc x).comp tendsto_snd)
  have b : map a atTop ≤ 𝓟 (Icc (shift (F 0) (-C)) (shift (F 0) C)) := by
    rw [le_principal_iff, mem_map]
    exact Eventually.of_forall fun n =>
      ⟨((S.flat _).le_iff (ha n)).mpr (.of_forall fun x => (abs_le.mp (hb n x)).1),
        ((ha n).le_iff (S.flat _)).mpr (.of_forall fun x => (abs_le.mp (hb n x)).2)⟩
  obtain ⟨z, -, h⟩ := isComplete_Icc_rk _ _ _ cs b
  exact ⟨z, .lim ha ⟨C, .of_forall fun _ _ => hb ..⟩ hc h⟩

open Classical in
def paint (q : Set (ι → ℝ)) (u v : ℝ) (x) := if x ∈ q then u else v

variable (S)

open Classical in
theorem visible_paint {q : Set (ι → ℝ)} (hq : MeasurableSet q) (u v : ℝ) :
    S.Visible (paint q u v) := by
  let m : MeasurableSpace (ι → ℝ) :=
    { MeasurableSet' q := ∀ u v, S.Visible (paint q u v)
      measurableSet_empty := by intro _ b; unfold paint; simpa using S.visible_const b
      measurableSet_compl q h := by
        intro a b
        have : paint qᶜ a b = paint q b a := by ext; simp [paint, ite_not]
        rw [this]; exact h ..
      measurableSet_iUnion R h := by
        intro a b
        have vn (n : ℕ) : S.Visible (paint (⋃ i ≤ n, R i) a b) := by
          induction n with
          | zero => simpa using h 0 a b
          | succ n ih =>
            rw [biUnion_le_succ]
            rcases le_total a b with hab|hab
            · convert ih.inf (h (n+1) a b) using 1
              ext x
              simp only [paint, mem_union, Pi.inf_apply]
              grind
            · convert ih.sup (h (n+1) a b) using 1
              ext x
              simp only [paint, mem_union, Pi.sup_apply]
              grind
        refine Visible.lim (C := max |a| |b|) vn (fun n x => ?_) (fun x => ?_)
        · unfold paint
          split <;> simp
        · apply tendsto_const_nhds.congr'
          by_cases hx : x ∈ ⋃ i, R i
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
            filter_upwards [eventually_ge_atTop j] with n hn
            simp only [paint, ite_eq_left hx, ite_eq_left
              (show x ∈ ⋃ i ≤ n, R i from mem_iUnion₂.mpr ⟨j, hn, hj⟩)]
          · simp only [mem_iUnion, not_exists] at hx
            exact .of_forall fun n => by simp [paint, hx] }
  have H : Measurable[m, MeasurableSpace.pi] (fun x : ι → ℝ => x) := by
    refine Measurable.of_eval (fun i => ?_)
    refine measurable_of_Iio (fun r => ?_)
    intro a b
    let g (n : ℕ) (x : ι → ℝ) :=
      min (max a b) (max (min a b) (b + n * ((r - x i) * (a - b))))
    have vn (n : ℕ) : S.Visible (g n) := by
      refine Visible.inf (S.visible_const _) (Visible.sup (S.visible_const _) ?_)
      convert S.visible_aff (Pi.single i (-(n * (a-b)))) (b+n*r*(a-b)) using 1
      ext x; rw [single_dotProduct]; ring
    refine Visible.lim (C := max |a| |b|) vn (fun n x => ?_) (fun x => ?_)
    · unfold g
      grind
    simp only [paint, mem_preimage, mem_Iio]
    apply tendsto_const_nhds.congr'
    by_cases hx : x i < r
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - x i))
      filter_upwards [eventually_ge_atTop k] with n hn
      have hm := (div_lt_iff₀ (sub_pos.mpr hx)).mp (hk.trans_le (Nat.cast_le.mpr hn))
      rw [ite_eq_left hx]
      unfold g
      rcases le_total a b with hab|hab
      · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm.le) (sub_nonpos.mpr hab)
        grind
      · have := mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hab)
        grind
    · exact .of_forall fun n => by
        rw [ite_eq_right hx]
        unfold g
        have hm : n * (r - x i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (sub_nonpos.mpr (not_lt.mp hx))
        rcases le_total a b with hab|hab
        · have := mul_nonneg_of_nonpos_of_nonpos hm (sub_nonpos.mpr hab)
          grind
        · have := mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr hab)
          grind
  exact H hq u v

open Classical in
/-- Read a spectral cell, changing from `v` to `u` on the cell. -/
def cell (q : Set (ι → ℝ)) (u v : ℝ) : X :=
  if h : MeasurableSet q then (visible_paint S h u v).choose else F 0

theorem read_cell {q : Set (ι → ℝ)} (hq : MeasurableSet q) (u v : ℝ) :
    S.Reads (paint q u v) (S.cell q u v) := by
  rw [cell, dite_eq_left hq]
  exact (visible_paint S hq u v).choose_spec

theorem rk_cell {q : Set (ι → ℝ)} (hq : MeasurableSet q) (u v : ℝ) :
    rk (S.cell q u v) = rk (shift (F 0) v) + S.μ.real q * (u-v) := by
  classical
  rw [(read_cell S hq u v).rk_eq, (flat S v).rk_eq]
  have e (x) : paint q u v x = v + q.indicator (fun _ => u-v) x := by
    by_cases hx : x ∈ q <;> simp [paint, hx]
  simp_rw [e]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hq),
    integral_indicator hq, setIntegral_const, smul_eq_mul, add_assoc]

end Stereo

/-- Joint flat via the chord criterion. -/
structure Planar (F : (ι → ℝ) → X) : Prop where
  bounded (u) : IsScalarBound (F 0) (F u)
  chord (u v) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s : ℝ) :
    F ((1 - t) • u + t • v) ≤ shift (F u) (t * s) ⊔ shift (F v) (t * s - s)
  rank (u v) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    rk (F ((1 - t) • u + t • v)) = (1 - t) * rk (F u) + t * rk (F v)

universe u v

class StereoAPI : Prop where
  available {ι : Type u} [Fintype ι] {X : Type v} [Lattice X] [Ranked X] [BT X] [RankCC X]
    {F : (ι → ℝ) → X} : Planar F → Nonempty (Stereo F)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
