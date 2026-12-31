module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Payment
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Covariance
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain.Energy

/-! The optical optimizer test, giving faith from the diagonal two-probe law. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape

open ArithmeticIntersections Delta
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B : Box L} {q : Probe L}
    {α : Measure (X × X)}

structure Diagonal (t : SlotTape R L X) (q : Probe L) (α : Measure (X × X)) : Prop where
  corr {s u : Set X} : MeasurableSet s → MeasurableSet u →
    Tendsto (fun i => t.info q s (t.anchor q u i) / (q.high i).mass) q.flt
      (𝓝 (t.mult * α.real (s ×ˢ u)))

variable [LengthComplete R.G]

structure Faith (t : SlotTape R L X) (q : Probe L)
    (P : PrimePlaces R) (U : Set Nat.Primes) (σ : Measure X) : Prop
    extends t.Informed q P U σ where
  bound {s : Set X} (hs : MeasurableSet s) (V) : t.info q s V ≤ σ.real s * rk V

namespace Informed

variable (h : t.Informed q P U σ)
include h

private theorem grid_test {f : t.base.Cut → ℝ} (hf : t.Optical f)
    {s} (hs : MeasurableSet s) {m : ℝ}
    (hm : Tendsto (fun i => f (t.anchor q s i) / (q.high i).mass) q.flt (𝓝 (t.mult * m)))
    {n : ℕ} (hn : 0 < n) :
    gridMean n (fun r => t.info q s (opt f ⊥ ⊤ r)) ≤ t.base.rank * m := by
  let R i r := rk (t.anchor q s i ⊓ opt f ⊥ ⊤ r)
  have ht r : Tendsto (fun i => R i r / (q.high i).mass) q.flt
      (𝓝 (t.info q s (opt f ⊥ ⊤ r) / t.width)) := by
    simp only [R, inf_comm (t.anchor q s _)]
    exact h.tendsto_optic (hf.optic_opt h.valid t.optic_bot h.valid.optic_top bot_le r) hs
  have hg : Tendsto (fun i => gridMean n (R i) / (q.high i).mass) q.flt
      (𝓝 (gridMean n (fun r => t.info q s (opt f ⊥ ⊤ r)) / t.width)) := by
    simp only [gridMean, mul_div_assoc, Finset.sum_div]
    exact (tendsto_finsetSum _ fun j _ => ht _).const_mul _
  rw [h.rank, mul_right_comm, ← div_le_iff₀ h.width_pos]
  apply le_of_tendsto_of_tendsto hg hm
  filter_upwards [h.fit] with i hi
  apply div_le_div_of_nonneg_right _ (q.high i).mass_pos.le
  obtain ⟨y, c, g⟩ := hf.exists_split h.valid hi hs
  exact hf.grid_inf_le c.disjoint g c.sup_eq_top hn

variable (d : t.Diagonal q α)
include d

theorem bound_of_diagonal {s} (hs : MeasurableSet s)
    (he : α.real (s ×ˢ s) = σ.real s ^ 2) (x : t.base.Cut) :
    t.info q s x ≤ σ.real s * rk x := by
  have hm : t.info q s ⊤ = σ.real s * rk (⊤ : t.base.Cut) := by
    rw [h.info_top hs, Sb.rk_top, mul_comm]; rfl
  have test (c : ℝ) (hc : 0 < c) :
      2 * (t.info q s x - σ.real s * rk x) ≤ c * rk x := by
    have e := (h.gain s).energy_test (h.info_le s) measureReal_nonneg hm
      (fun _ hn => h.grid_test (h.optical hs) hs (d.corr hs hs) hn) x hc.le
    have ht : rk (⊤ : t.base.Cut) = t.base.rank := Sb.rk_top _
    rw [he, ht] at e
    apply le_of_mul_le_mul_left _ hc
    linear_combination e
  have lim : Tendsto (fun c : ℝ => c * rk x) (𝓝[>] 0) (𝓝 (0 * rk x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  have : 2 * (t.info q s x - σ.real s * rk x) ≤ 0 * rk x :=
    ge_of_tendsto lim (eventually_nhdsWithin_of_forall test)
  linarith

theorem psd_finite {ι : Type*} (a : Finset ι) (s : ι → Set X) (c : ι → ℝ)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hc : ∀ i ∈ a, c i ∈ Icc 0 1) :
    (∑ i ∈ a, c i * σ.real (s i)) ^ 2 ≤
      ∑ j ∈ a, c j * ∑ i ∈ a, c i * α.real (s i ×ˢ s j) := by
  let f x := ∑ i ∈ a, c i * t.info q (s i) x
  have hf : t.Optical f := Optical.sum fun i hi => (h.optical (hs i)).mul (hc i hi).1
  have hr x : f x ≤ rk x := calc
    _ ≤ ∑ i ∈ a, t.info q (s i) x := Finset.sum_le_sum fun i hi =>
      mul_le_of_le_one_left (h.info_nonneg ..) (hc i hi).2
    _ ≤ _ := (h.sum_info (fun i _ => hs i)
      (fun _ _ _ _ hne => hd hne) x).trans (h.info_le _ _)
  have hb : 0 ≤ ∑ i ∈ a, c i * σ.real (s i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi).1 measureReal_nonneg
  have ht : rk (⊤ : t.base.Cut) = t.base.rank := Sb.rk_top _
  have hm : f ⊤ = (∑ i ∈ a, c i * σ.real (s i)) * rk (⊤ : t.base.Cut) := by
    rw [ht, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [h.info_top (hs i)]; ring
  let m j := ∑ i ∈ a, c i * α.real (s i ×ˢ s j)
  have corr j : Tendsto (fun k => f (t.anchor q (s j) k) / (q.high k).mass) q.flt
      (𝓝 (t.mult * m j)) := by
    simp only [f, m, Finset.sum_div, mul_div_assoc, Finset.mul_sum]
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [mul_left_comm]
    exact (d.corr (hs i) (hs j)).const_mul _
  have grid n (hn : 0 < n) : gridMean n (fun r => f (opt f ⊥ ⊤ r)) ≤
      (∑ j ∈ a, c j * m j) * t.base.rank := by
    let g i r := t.info q (s i) (opt f ⊥ ⊤ r)
    change gridMean n (fun r => ∑ i ∈ a, c i * g i r) ≤ _
    rw [gridMean.sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [gridMean.mul, mul_assoc, mul_comm (m j)]
    exact mul_le_mul_of_nonneg_left (h.grid_test hf (hs j) (corr j) hn) (hc j hj).1
  have e := hf.energy_test hr hb hm grid ⊥ (le_refl 0)
  rw [ht, mul_zero, zero_mul, add_zero, zero_pow (by decide), zero_mul, sub_zero] at e
  exact le_of_mul_le_mul_right e (h.rank.symm ▸ mul_pos h.mult_pos h.width_pos)


theorem psd [IsFiniteMeasure α] (f : SimpleFunc X ℝ) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂σ)^2 ≤ ∫ p, f p.1 * f p.2 ∂α := by
  have := h.prob
  let s i := f ⁻¹' {i}
  have hs i : MeasurableSet (s i) := f.measurable (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j ne
    exact disjoint_left.mpr fun _ (hi : _ = i) (hj : _ = j) => ne (hi.symm.trans hj)
  have hc i (hi : i ∈ f.range) : i ∈ Icc 0 1 := by
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hi
    exact hf x
  let g j i := (s i ×ˢ s j).indicator (fun _ => i * j)
  have hg j i : Integrable (g j i) α :=
    (integrable_const _).indicator ((hs i).prod (hs j))
  have eq p : f p.1 * f p.2 = ∑ j ∈ f.range, ∑ i ∈ f.range, g j i p := by
    have mem x : f x ∈ f.range := SimpleFunc.mem_range.mpr ⟨x,rfl⟩
    rw [Finset.sum_eq_single_of_mem _ (mem p.2)]
    · rw [Finset.sum_eq_single_of_mem _ (mem p.1)]
      · symm; exact indicator_of_mem (show p ∈ (s (f p.1) ×ˢ s (f p.2)) from ⟨rfl,rfl⟩) _
      intro i _ ne
      exact indicator_of_notMem (fun hh => ne (Eq.symm hh.1)) _
    intro j _ ne
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hh => ne (Eq.symm hh.2)) _
  have lhs : (∫ x, f x ∂σ) = ∑ i ∈ f.range, i * σ.real (s i) := by
    rw [f.integral_eq_sum f.integrable_of_isFiniteMeasure]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [lhs]
  apply (h.psd_finite d f.range s (fun i => i) hs hd hc).trans
  simp only [eq]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hg j i)]
  apply Finset.sum_le_sum
  intro j _
  rw [integral_finsetSum _ (fun i _ => hg j i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp [g]
  rw [integral_indicator_const _ ((hs i).prod (hs j)), smul_eq_mul]
  exact le_of_eq (by ring)

theorem faith [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [IsFiniteMeasure α]
    (v : X → V) (cont : Continuous v) (inj : Function.Injective v)
    (h1 : α.map Prod.fst = σ)
    (h2 : α.map Prod.snd = σ)
    (law : α.map (fun p => inner ℂ (v p.1) (v p.2)) =
      (σ.prod σ).map (fun p => inner ℂ (v p.1) (v p.2))) :
    t.Faith q P U σ := by
  have := h.prob
  exact ⟨h, fun hs => h.bound_of_diagonal d hs
    (diagonal_masses_eq_sq α σ v cont inj h1 h2 law (h.psd d) hs)⟩

end Informed

namespace Faith

variable (h : t.Faith q P U σ)
include h

theorem info_cell (hb : B.mass < t.width) {s u} (hs : MeasurableSet s)
    (hu : MeasurableSet u) :
    t.info q s ((t.mark B).cell u) = σ.real s * rk ((t.mark B).cell u) := by
  apply le_antisymm (h.bound hs _)
  obtain ⟨V, c, e⟩ := (h.optical hs).exists_split h.valid hb hu
  unfold Delta.Split at e
  rw [c.sup_eq_top, h.info_top hs] at e
  have hr : rk ((t.mark B).cell u) + rk V = t.base.rank := by
    rw [← rk_sup_add_rk_inf, c.inf_eq_bot, rk_bot, add_zero, c.sup_eq_top, Sb.rk_top]
    rfl
  linear_combination h.bound hs V + e + σ.real s * hr

theorem overlap_cell (hb : B.mass < t.width) {s u} (hs : MeasurableSet s)
    (hu : MeasurableSet u) :
    Tendsto (fun i => q.overlap P U t.base B i (t.anchor q s i) ((t.mark B).cell u))
      q.flt (𝓝 (σ.real s * rk ((t.mark B).cell u))) := by
  rw [← h.info_cell hb hs hu]
  simpa only [top_inf_eq] using h.overlap_limit h.valid.optic_top hb hs hu

end Faith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape
