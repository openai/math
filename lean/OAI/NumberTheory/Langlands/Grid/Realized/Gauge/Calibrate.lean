module

public import OAI.NumberTheory.Langlands.Grid.Realized
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.Grid.GridGen

/-!
# Calibrating superadditive functionals on a grid

Think of all supporting linear majorants of `p` at `T`. We want points at
which all of them agree with `p` (and also an auxiliary `q ≤ p`); this
is an additive face. Rather than construct any support we use increments:
`X` is good if
`p(X+Z) − q(X) ≤ sup_n (p(nT+Z) − n p(T))` throughout. The right hand side
acts as a directional derivative capitalizing on any amount of `T`.

If `T = ∑ Xᵢ` and `p(T) = ∑ q(Xᵢ)`, all `Xᵢ` are good.
Clipping them preserves goodness; thus so are all their level indicators
by closedness, then the event indicators they lattice generate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Grid

open Set MeasureTheory

variable {L Ω : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}

namespace Realized

/-- Parameters to calibrate a price, optionally with a second test (`q`). -/
structure Gauge (G : Grid Ω L) where
  T : Realized G
  p : Realized G → ℝ
  q : Realized G → ℝ
  hp : Price p
  hq : Price q
  le (X) : q X ≤ p X

namespace Gauge

/-- Calibrated wrt increments above multiples of the reference point. -/
def Good (g : Gauge G) (X : Realized G) : Prop :=
  ∀ Z ε, 0 < ε → ∃ n : ℕ, g.p (X+Z) - g.q X ≤ g.p (n • g.T + Z) - n * g.p g.T + ε

variable {g : Gauge G} {X Y : Realized G}

lemma Good.eq (hx : g.Good X) : g.p X = g.q X := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε h => ?_) (g.le _)
  obtain ⟨n,hn⟩ := hx 0 ε h
  rw [add_zero, add_zero, g.hp.nsmul] at hn
  linarith

private lemma Good.aux (hx : g.Good X) (hy : g.Good Y) (Z : Realized G) (ε : ℝ) (h : 0 < ε) :
    ∃ n : ℕ, g.p (X+Y+Z) - g.q X - g.q Y ≤ g.p (n • g.T + Z) - n * g.p g.T + ε := by
  obtain ⟨n,hn⟩ := hx (Y+Z) _ (half_pos h)
  rw [← add_assoc X, add_left_comm (n • _) Y] at hn
  obtain ⟨m,hm⟩ := hy (n • g.T + Z) _ (half_pos h)
  refine ⟨m+n, ?_⟩
  rw [add_smul, add_assoc (m • _), Nat.cast_add, add_mul]
  linarith only [hn,hm]

lemma Good.add (hx : g.Good X) (hy : g.Good Y) : g.Good (X+Y) := by
  intro Z ε h
  obtain ⟨n,hn⟩ := hx.aux hy Z ε h
  exact ⟨n, le_trans (by linarith only [g.hq.super X Y]) hn⟩

lemma Good.add_eq (hx : g.Good X) (hy : g.Good Y) :
    g.p (X+Y) = g.p X + g.p Y := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε h => ?_) (g.hp.super ..)
  obtain ⟨n,hn⟩ := hx.aux hy 0 ε h
  rw [add_zero, add_zero, g.hp.nsmul] at hn
  rw [hx.eq,hy.eq]
  linarith

lemma good_zero (g : Gauge G) : g.Good 0 := by
  intro Z ε h
  exact ⟨0, by simpa [g.hq.zero] using h.le⟩

lemma Good.nsmul (hx : g.Good X) (n : ℕ) : g.Good (n • X) := by
  induction n with
  | zero => simpa using g.good_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

lemma Good.of_add (hx : g.Good (X+Y)) (e : g.q (X+Y) = g.q X + g.q Y) : g.Good X := by
  intro Z ε h
  obtain ⟨n,hn⟩ := hx Z ε h
  rw [e, add_right_comm] at hn
  exact ⟨n, le_trans (by linarith only [g.hp.super (X+Z) Y, g.le Y]) hn⟩

lemma good_const (g : Gauge G) (c : ℝ) : g.Good (constant c) :=
  Good.of_add (by rw [add_constant_neg]; exact g.good_zero) (g.hq.const _ (-c))

lemma Good.lo (hx : g.Good X) (c : ℝ) : g.Good (X ⊓ constant c) := by
  apply Good.of_add (Y := X ⊔ constant c)
  · rw [clip]; exact hx.add (g.good_const _)
  · rw [clip, g.hq.cut]

lemma Good.hi (hx : g.Good X) (c : ℝ) : g.Good (X ⊔ constant c) := by
  apply Good.of_add (Y := X ⊓ constant c)
  · rw [add_comm, clip]; exact hx.add (g.good_const _)
  · rw [add_comm, clip, add_comm (g.q _), g.hq.cut]


theorem good_generators (g : Gauge G) {ι : Type*} [Fintype ι] (X : ι → Realized G)
    (ht : g.T = ∑ i, X i) (h : g.p g.T ≤ ∑ i, g.q (X i)) (i : ι) : g.Good (X i) := by
  classical
  let s := Finset.univ.erase i
  let Y := ∑ j ∈ s, X j
  have e : X i + Y = g.T := (Finset.add_sum_erase _ X (Finset.mem_univ i)).trans ht.symm
  have h' : g.p g.T ≤ g.q (X i) + g.p Y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    exact h.trans (add_le_add le_rfl ((g.hq.super_sum s X).trans (g.le Y)))
  intro Z ε hε
  refine ⟨1, ?_⟩
  have H := g.hp.super (X i + Z) Y
  rw [add_right_comm, e] at H
  rw [one_smul, Nat.cast_one, one_mul]
  linarith only [h',H,hε]

open _root_.Filter Topology

lemma good_limit {X : ℕ → Realized G} {Y : Realized G}
    (h : Tendsto X atTop (𝓝 Y)) (hx : ∀ i, g.Good (X i)) : g.Good Y := by
  intro Z ε hε
  have c : Continuous (fun U => g.p (U+Z) - g.q U) :=
    (g.hp.cts.comp (continuous_add_right Z)).sub g.hq.cts
  obtain ⟨i,hi⟩ := ((c.tendsto _ |>.comp h).eventually_const_lt (sub_lt_self _ (half_pos hε))).exists
  simp only [Function.comp_apply] at hi
  obtain ⟨n,hn⟩ := hx i Z _ (half_pos hε)
  exact ⟨n, by linarith only [hi,hn]⟩

lemma Good.level {x : Ω → ℝ} (hx : g.Good X) (r : X.Is x) (t : ℝ) :
    g.Good (ind (r.event_gt t)) := by
  let Y (n : ℕ) := (n • (X + constant (-t)) ⊔ constant 0) ⊓ constant 1
  let y (n : ℕ) (ω : Ω) := min (max (n * (x ω + -t)) 0) 1
  have ry (n) : (Y n).Is (y n) :=
    (((r.add (is_constant _)).nsmul n).sup (is_constant 0)).inf (is_constant 1)
  refine good_limit (X := Y) ?_ (fun n => (((hx.add (g.good_const _)).nsmul n).hi 0).lo 1)
  let s := {ω | t < x ω}
  let z := s.indicator fun _ => (1 : ℝ)
  have rz : (ind (G := G) (r.event_gt t)).Is z := is_ind _
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun n => (ry n).dist rz]
  have h : Tendsto (fun n => ∫ ω, (y n ω - z ω)^2 ∂G.law) atTop (𝓝 (∫ _ : Ω, 0 ∂G.law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact (((ry n).meas.sub rz.meas).pow_const _).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => .of_forall fun ω => ?_
      have hy : 0 ≤ y n ω := le_min (le_max_right ..) zero_le_one
      have hy' : y n ω ≤ 1 := min_le_right ..
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [z]
      rw [indicator_apply]
      split <;> nlinarith
    · refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
      by_cases e : ω ∈ s
      · have hz : z ω = 1 := indicator_of_mem e _
        have hx' : 0 < x ω + -t := sub_pos.mpr e
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (eventually_ge_atTop (1 / (x ω + -t)))] with n hn
        have hy : y n ω = 1 :=
          min_eq_right (((div_le_iff₀ hx').mp hn).trans (le_max_left ..))
        simp [hy,hz]
      · have hz : z ω = 0 := indicator_of_notMem e _
        have hx' : x ω + -t ≤ 0 := sub_nonpos.mpr (not_lt.mp e)
        filter_upwards with n
        simp [hz, y, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx')]
  simpa using h.sqrt

variable {s t : Set Ω}

lemma ind_union_inter (hs : UpperEvent s) (ht : UpperEvent t) :
    ind (G := G) (hs.union ht) + ind (hs.inter ht) = ind hs + ind ht := by
  refine ((is_ind _).add (is_ind _)).ext ((is_ind _).add (is_ind _)) fun ω => ?_
  by_cases ω ∈ s <;> by_cases ω ∈ t <;> simp_all [indicator]

lemma Good.union {hs : UpperEvent s} {ht : UpperEvent t}
    (hs' : g.Good (ind hs)) (ht' : g.Good (ind ht)) : g.Good (ind (hs.union ht)) := by
  have e : ind (G := G) (hs.union ht) = (ind hs + ind ht) ⊓ constant 1 := by
    refine (is_ind _).ext (((is_ind _).add (is_ind _)).inf (is_constant _)) fun ω => ?_
    by_cases ω ∈ s <;> by_cases ω ∈ t <;> simp_all [indicator]
  rw [e]; exact (hs'.add ht').lo _

lemma Good.inter {hs : UpperEvent s} {ht : UpperEvent t}
    (hs' : g.Good (ind hs)) (ht' : g.Good (ind ht)) : g.Good (ind (hs.inter ht)) := by
  have e : ind (G := G) (hs.inter ht) =
      ((ind hs + ind ht) + constant (-1)) ⊔ constant 0 := by
    refine (is_ind _).ext
      ((((is_ind _).add (is_ind _)).add (is_constant _)).sup (is_constant _)) fun ω => ?_
    by_cases h : ω ∈ s <;> by_cases h' : ω ∈ t <;> norm_num [indicator,h,h']
  rw [e]; exact ((hs'.add ht').add (g.good_const _)).hi _

open scoped symmDiff

lemma dist_ind (hs : UpperEvent s) (ht : UpperEvent t) :
    dist (ind (G := G) hs) (ind ht) = Real.sqrt (G.law.real (s ∆ t)) := by
  rw [(is_ind _).dist (is_ind _)]
  have e (ω : Ω) :
      (s.indicator (fun _ => (1 : ℝ)) ω - t.indicator (fun _ => 1) ω)^2 =
        (s ∆ t).indicator (fun _ => (1 : ℝ)) ω := by
    by_cases h : ω ∈ s <;> by_cases h' : ω ∈ t <;> simp [indicator,h,h', Set.mem_symmDiff]
  simp_rw [e, integral_indicator (hs.meas.symmDiff ht.meas)]
  simp

lemma good_all {Ω : Type*} [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {G : Grid Ω L} {g : Gauge G} {ι : Type*} [Countable ι] {f : ι → Set Ω}
    (hf : ∀ i, UpperEvent (f i)) (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    (hg : ∀ i, g.Good (ind (hf i))) {s : Set Ω} (hs : UpperEvent s) : g.Good (ind hs) := by
  have base : ∀ p : Expr ι, g.Good (ind (p.upperEvent hf)) := by
    intro p
    induction p with
    | top =>
      have e : ind (G := G) .univ = constant 1 :=
        (is_ind _).ext (is_constant _) fun ω => by simp
      exact e.symm ▸ g.good_const 1
    | bot =>
      have e : ind (G := G) .empty = constant 0 :=
        (is_ind _).ext (is_constant _) fun ω => by simp
      exact e.symm ▸ g.good_const 0
    | var i => exact hg i
    | sup _ _ ih ih' => exact ih.union ih'
    | inf _ _ ih ih' => exact ih.inter ih'
  obtain ⟨u, hu, hpos, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hp using fun n => exists_expr hf hr G.law hs (hpos n)
  refine good_limit ?_ fun n => base (p n)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun n => Real.sqrt (u n)) atTop (𝓝 0) := by simpa using hlim.sqrt
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
  rw [dist_comm, dist_ind]
  exact Real.sqrt_le_sqrt (hp n).le

end OAI.NumberTheory.Langlands.Grid.Realized.Gauge
