module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof
import OAI.Analysis.Langlands.Square.Slice
import OAI.NumberTheory.Langlands.Lipschitz
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Energy of pictures: approximation

We use normalized angular taps and log-temperature windows (`Plate`).
Define bounded a.e. convergence of these data (`Develop`) in a fixed
rectangle of windows. Prove energy continuity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT Analysis.Langlands.Square Filter Topology _root_.MeasureTheory Set
open Bose (Body Band excessEnergy)

structure Plate (ι : Type) where
  tap : Profile
  ink : ι → Image

namespace Plate

variable {ι : Type}

def interval (q : ℕ) (b : ℝ) := Icc (b - Real.log q) b
abbrev Valid (q : ℕ) (b : ℝ) (f : ℂ → ℝ) :=
  Band (Real.exp (-b)) (q * Real.exp (-b)) f

structure Good (q : ℕ) (b : ι → ℝ) (p : Plate ι) : Prop where
  ht : IsTap p.tap
  hg : ∀ i, Mask (p.ink i) (interval q (b i))

/-- Bounded convergence in common windows
(only assuming the data of the sequence, not the target, are good). -/
structure Develop (q : ℕ) (b : ι → ℝ) (P : ℕ → Plate ι) (p : Plate ι) : Prop where
  good : ∀ n, Good q b (P n)
  tb : ∃ c, ∀ n a, a ∈ arc → |(P n).tap a| ≤ c
  tc : ∀ᵐ a ∂ω, Tendsto (fun n => (P n).tap a) atTop (𝓝 (p.tap a))
  gb : ∀ i, ∃ c, ∀ n, TopLE ((P n).ink i) c
  gc : ∀ i, ∀ᵐ x ∂rays, Tendsto (fun n => (P n).ink i x) atTop (𝓝 (p.ink i x))

/-- Realizing the plate exactly at a specified time. -/
structure Stock (q : ℕ) (b : ι → ℝ) (p : Plate ι) (t : ℝ)
    (B : Body) (f : ι → ℂ → ℝ) : Prop where
  tap : Realized p.tap t B
  ink : ∀ i, shadow (f i) =ᵐ[rays] p.ink i
  valid : ∀ i, Valid q (b i) (f i)

/-- The canonical approximants by realizable plates. -/
def approx (p : Plate ι) (n : ℕ) : Plate ι :=
  ⟨outline (sketch p.tap n) n, fun i => shadow (paint (p.ink i) n)⟩

/-- Shift in tap. -/
def add (p : Plate ι) (u : ℝ) : Plate ι :=
  ⟨fun a => p.tap a + u, p.ink⟩

variable {p p' : Plate ι} {P P' : ℕ → Plate ι} {q : ℕ} {b : ι → ℝ}

lemma interval_narrow (q : ℕ) (x) : Narrow (Real.log q) (interval q x) :=
  narrow_Icc (by linarith)

lemma interval_exists {I} (h : Narrow (Real.log q) I) : ∃ x, I ⊆ interval q x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a + Real.log q, by simpa [interval]⟩

lemma valid_exists {f a} (h : Band a (q*a) f) : ∃ x, Valid q x f :=
  ⟨-Real.log a, by simpa [Valid,Real.exp_log h.pos]⟩

lemma exp_edge (hq : 0 < q) (x : ℝ) :
    Real.exp (-(x - Real.log q)) = q * Real.exp (-x) := by
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]

lemma mask_of_valid {f x g} (hq : 0 < q) (h : Valid q x f)
    (hg : shadow f =ᵐ[rays] g) :
    Mask g (interval q x) := by
  have hc : Continuous (shadow f) :=
    (h.pl.continuous.comp continuous_coord).div continuous_radius (fun y => (radius_pos y).ne')
  apply mask_of_memLp (interval_narrow q x)
  · refine MemLp.ae_eq hg ?_
    obtain ⟨C,hC⟩ := h.pl.exists_lipschitz
    apply memLp_top_of_bound hc.aestronglyMeasurable (C * 2)
    filter_upwards [D_coord_ae] with y hy
    rw [shadow,norm_div, Real.norm_of_nonneg (radius_pos y).le, div_le_iff₀ (radius_pos _),
      mul_assoc, ← hy]
    have h0 := hC.dist_le_mul (coord y) 0
    rw [h.at_zero,dist_zero_right,dist_zero_right] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (norm_le _) (by positivity))
  · filter_upwards [hg] with y hy
    rw [← hy]
    exact div_nonneg (h.nonneg _) (radius_pos y).le
  · filter_upwards [D_coord_ae,hg] with y hy hgy hn
    rw [← hgy,shadow] at hn
    have hf : f (coord y) ≠ 0 := fun z => hn (by rw [z,zero_div])
    have hm := h.mem _ ((h.nonneg _).lt_of_ne hf.symm)
    rw [hy,radius,← exp_edge hq] at hm
    simp only [Real.exp_lt_exp,neg_lt_neg_iff] at hm
    exact ⟨hm.2.le, hm.1.le⟩

lemma Stock.good {t B f} (h : Stock q b p t B f)
    (hq : ι → 0 < q) (ht : IsTap p.tap) : Good q b p :=
  ⟨ht, fun i => mask_of_valid (hq i) (h.valid i) (h.ink i)⟩

lemma Good.stock (h : Good q b p) (hq : ι → 0 < q) (n : ℕ) :
    Stock q b (p.approx n) n (sketch p.tap n) (fun i => paint (p.ink i) n) := by
  refine ⟨outline_realized _ _,fun _ => .rfl, ?_⟩
  intro i
  have hi := (h.hg i).toFrame.paint_ok.band (h.hg i).band n
  rwa [exp_edge (hq i)] at hi

lemma Good.approx (h : Good q b p) (hq : ι → 0 < q) : Develop q b p.approx p := by
  have hs := h.ht.sketch_ok
  refine ⟨fun n => (h.stock hq n).good hq (outline_isTap _ _),?_,?_,?_,
    fun i => (h.hg i).toFrame.paint_ok.tends⟩
  · obtain ⟨C,hC⟩ := hs.bound
    obtain ⟨c,hc⟩ := h.ht.bound
    refine ⟨max c C,fun n a ha => abs_le.mpr ⟨?_, (hC n a ha).trans (le_max_right ..)⟩⟩
    exact le_trans (neg_le_neg (le_max_left ..)) ((abs_le.mp (hc a ha)).1.trans (hs.le n a))
  · filter_upwards [ae_arcOpen] with a ha
    exact tendsto_const_nhds.congr' ((hs.eq a ha).mono fun _ e => e.symm)
  · intro i
    obtain ⟨M,hM⟩ := (h.hg i).toFrame.paint_ok.bound
    refine ⟨M,fun n => ?_⟩
    filter_upwards [D_coord_ae] with y hy
    exact (div_le_iff₀ (radius_pos y)).mpr ((hM n (coord y)).trans_eq (by rw [hy]))

lemma Good.const (h : Good q b p) : Develop q b (fun _ => p) p := by
  obtain ⟨C,hC⟩ := h.ht.bound
  refine ⟨fun _ => h, ⟨C, fun _ => hC⟩, Eventually.of_forall (fun _ => tendsto_const_nhds), ?_,
    fun _ => Eventually.of_forall (fun _ => tendsto_const_nhds)⟩
  intro i
  have hl := ae_le_lpNorm_exponent_top (h.hg i).reg
  exact ⟨_,fun _ => hl.mono fun _ h => le_trans (le_abs_self _) h⟩

lemma Develop.comp (h : Develop q b P p) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Develop q b (P ∘ r) p := by
  obtain ⟨C,hC⟩ := h.tb
  refine ⟨fun n => h.good _, ⟨C,fun n => hC _⟩, h.tc.mono (fun _ h => h.comp hr), ?_,
    fun i => (h.gc i).mono (fun _ h => h.comp hr)⟩
  intro i
  obtain ⟨c,hc⟩ := h.gb i
  exact ⟨c, fun _ => hc _⟩

lemma Good.add (h : Good q b p) (u : ℝ) : Good q b (p.add u) :=
  ⟨h.ht.add (.const u),h.hg⟩

lemma Develop.add (h : Develop q b P p) (u : ℝ) :
    Develop q b (fun n => (P n).add u) (p.add u) := by
  obtain ⟨C,hC⟩ := h.tb
  refine ⟨fun n => (h.good n).add u, ⟨C + |u|,fun n a ha => ?_⟩,
    h.tc.mono (fun _ h => h.add_const u), h.gb, h.gc⟩
  exact (abs_add_le ..).trans (by gcongr; exact hC n a ha)

lemma Stock.add {t B f} (h : Stock q b p t B f) (u : ℝ) :
    Stock q b (p.add u) (t-u) B f := by
  refine ⟨?_,h.ink,h.valid⟩
  intro a ha
  change _ = p.tap a + u + _
  rw [h.tap a ha]
  ring

lemma Stock.later {t B f} (h : Stock q b p t B f) {s} (hs : t ≤ s) :
    Stock q b p s (B + Body.square (s - t)) f :=
  ⟨h.tap.later hs, h.ink, h.valid⟩

variable [Fintype ι]

def cost (k : ℝ) (p p' : Plate ι) : ℝ :=
  k * (∫ a, (p.tap a - p'.tap a)^2 ∂ω) +
    ∑ i, crossEnergy (p.tap - p'.tap) (p.ink i - p'.ink i)

@[simp] lemma cost_self (k : ℝ) (p : Plate ι) : cost k p p = 0 := by
  simp [cost,crossEnergy]

lemma Stock.cost_eq {t B B' f f'} (h : Stock q b p t B f)
    (h' : Stock q b p' t B' f') (k : ℝ) :
    k * B.energy B' + ∑ i, excessEnergy B B' (f i) (f' i) =
      area * cost k p p' := by
  rw [Body.energy,cost,mul_add,mul_left_comm k,Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg (fun r => area * (k * r)) ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · apply integral_congr_ae
    filter_upwards [ae_arc] with a ha
    rw [h.tap a ha,h'.tap a ha,add_sub_add_right_eq_sub]
  · have hc := B.continuous.sub B'.continuous
    have hd := (h.valid i).pl.continuous.sub (h'.valid i).pl.continuous
    have hm := (((hc.add hd).pow 2).sub (hc.pow 2)).measurable
    rw [excessEnergy,crossEnergy,integral_slice (by exact hm)]
    congr 1
    apply integral_congr_ae
    filter_upwards [h.ink i, h'.ink i, ae_rays] with x hx hx' ho
    rw [Pi.sub_apply, Pi.sub_apply, ← hx, ← hx', shadow, shadow, coord,
      B.smul _ (radius_pos x).le, B'.smul _ (radius_pos x).le,
      h.tap _ (arcOpen_subset_arc ho), h'.tap _ (arcOpen_subset_arc ho)]
    have := (radius_pos x).ne'
    field_simp
    ring

private lemma bdSq {x y : ℝ} (h : |x| ≤ y) : ‖x^2‖ ≤ y^2 := by
  rw [norm_pow, Real.norm_eq_abs]
  gcongr

lemma Develop.cost_limit (h : Develop q b P p) (h' : Develop q b P' p') (k : ℝ) :
    Tendsto (fun n => cost k (P n) (P' n)) atTop (𝓝 (cost k p p')) := by
  obtain ⟨A,hA⟩ := h.tb
  obtain ⟨A',hA'⟩ := h'.tb
  have ht (n) := (h.good n).ht.continuous.sub (h'.good n).ht.continuous
  have hb (n a) (ha : a ∈ arc) : |(P n).tap a - (P' n).tap a| ≤ A + A' :=
    (abs_sub ..).trans (add_le_add (hA n a ha) (hA' n a ha))
  have hc := (h.tc.and h'.tc).mono (fun _ hx => hx.1.sub hx.2)
  unfold cost crossEnergy
  simp only [Pi.sub_apply]
  refine Tendsto.add (Tendsto.const_mul k ?_) (tendsto_finsetSum _ fun i _ => ?_)
  · exact tendsto_integral_of_dominated_convergence (fun _ => (A + A')^2)
      (fun n => ((ht n).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_arc.mono fun a ha => bdSq (hb n a ha)) (hc.mono fun _ hx => hx.pow 2)
  obtain ⟨D,hD⟩ := h.gb i
  obtain ⟨D',hD'⟩ := h'.gb i
  have m (n) := (h.good n).hg i
  have m' (n) := (h'.good n).hg i
  let S : Set Xi := univ ×ˢ interval q (b i)
  have hs : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let r := (A + A' + (D + D'))^2 + (A + A')^2
  apply tendsto_integral_of_dominated_convergence (S.indicator fun _ => r)
  · intro n
    have ha := ((ht n).comp (continuous_fst (Y := ℝ))).aestronglyMeasurable (μ := rays)
    have hg := (m n).reg.aestronglyMeasurable.sub (m' n).reg.aestronglyMeasurable
    exact ((ha.add hg).pow 2).sub (ha.pow 2)
  · rw [integrable_indicator_iff hs]
    refine integrableOn_const ?_
    simp [S,rays,Measure.prod_prod,interval]
  · intro n
    filter_upwards [ae_rays,(m n).band,(m' n).band,(m n).nonneg,(m' n).nonneg,hD n,hD' n]
      with x ho hx hx' hn hn' hd hd'
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      have ht := hb n x.1 (arcOpen_subset_arc ho)
      refine (norm_sub_le ..).trans (add_le_add (bdSq ?_) (bdSq ht))
      refine (abs_add_le ..).trans (add_le_add ht ((abs_sub ..).trans ?_))
      rw [abs_of_nonneg hn,abs_of_nonneg hn']
      exact add_le_add hd hd'
    · have hout : x.2 ∉ interval q (b i) := fun z => hxS ⟨trivial,z⟩
      rw [indicator_of_notMem hxS, not_ne_iff.mp (mt hx hout), not_ne_iff.mp (mt hx' hout)]
      simp
  · have hf : Measure.QuasiMeasurePreserving Prod.fst rays ω :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hf.ae hc,h.gc i,h'.gc i] with x ht hx hx'
    exact ((ht.add (hx.sub hx')).pow 2).sub (ht.pow 2)

end Plate
/-- For nontrivial plates, freshness forces positive width. -/
lemma Thermal.Fresh.q_pos
    {K : Type} [Field K] {T : Thermal K} {ι L : Type}
    {y : T.Tag → ι → L → K} {q : ℕ}
    (hy : T.Fresh q y) (i : ι) : 0 < q := by
  obtain ⟨j,_⟩ := (eventually_true (f := omega.f)).exists
  obtain ⟨w⟩ := (inferInstance : Nonempty (T.Sample j))
  cases hy j w with
  | empty => exact isEmptyElim i
  | slot _ _ _ _ hq => rw [← hq]; exact Nat.card_pos

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
