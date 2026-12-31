module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps

/-!
# Density for profiles

The trick in lattice approximation used here is compactness in the
graph of a measurable function rather than Lusin continuity.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT
open MeasureTheory Set Filter Topology

public lemma sandwich_compact
    {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsCompact s) (ht : IsCompact t)
    (hns : s.Nonempty) (hnt : t.Nonempty)
    (P : L → X → Prop) (Q : L → Y → Prop)
    (hjoin : ∀ a b, ∃ c, (∀ x, P a x ∨ P b x → P c x) ∧
      ∀ y, Q a y → Q b y → Q c y)
    (hmeet : ∀ a b, ∃ c, (∀ x, P a x → P b x → P c x) ∧
      ∀ y, Q a y ∨ Q b y → Q c y)
    (hl : ∀ x ∈ s, ∀ y ∈ t, ∃ a, (∀ᶠ x' in 𝓝[s] x, P a x') ∧ (∀ᶠ y' in 𝓝[t] y, Q a y')) :
    ∃ a, (∀ x ∈ s, P a x) ∧ ∀ y ∈ t, Q a y := by
  have aux x (hx : x ∈ s) : ∃ a, (∀ᶠ x' in 𝓝[s] x, P a x') ∧ ∀ y ∈ t, Q a y := by
    apply ht.induction_on (p := fun u => ∃ a, (∀ᶠ x' in 𝓝[s] x, P a x') ∧ ∀ y ∈ u, Q a y)
    · obtain ⟨_,ha,-⟩ := hl x hx _ hnt.choose_spec
      exact ⟨_,ha,fun _ he => he.elim⟩
    · rintro _ _ e ⟨_,hp,hq⟩
      exact ⟨_,hp,fun y hy => hq y (e hy)⟩
    · rintro _ _ ⟨a,hp,hq⟩ ⟨b,hp',hq'⟩
      obtain ⟨c,hcp,hcq⟩ := hmeet a b
      exact ⟨c, (hp.and hp').mono fun _ i => hcp _ i.1 i.2,
        fun y h => hcq y (Or.imp (hq y) (hq' y) h)⟩
    · intro y hy
      obtain ⟨a,hp,hq⟩ := hl x hx y hy
      exact ⟨_,hq,a,hp,fun _ i => i⟩
  apply hs.induction_on (p := fun u => ∃ a, (∀ x ∈ u, P a x) ∧ ∀ y ∈ t, Q a y)
  · obtain ⟨_,-,hq⟩ := aux _ hns.choose_spec
    exact ⟨_,fun _ he => he.elim,hq⟩
  · rintro _ _ e ⟨_,hp,hq⟩
    exact ⟨_,fun x hx => hp x (e hx),hq⟩
  · rintro _ _ ⟨a,hp,hq⟩ ⟨b,hp',hq'⟩
    obtain ⟨c,hcp,hcq⟩ := hjoin a b
    exact ⟨c, fun x h => hcp x (Or.imp (hp x) (hp' x) h),
      fun y h => hcq y (hq y h) (hq' y h)⟩
  · intro x hx
    obtain ⟨a,hp,hq⟩ := aux x hx
    exact ⟨_,hp,a,fun _ i => i,hq⟩

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PolishSpace X] [LocallyCompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} {f : X → ℝ}

private lemma graphs (hf : AEMeasurable f μ) (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ k : ℕ → Set (X × ℝ),
      (∀ n, IsCompact (k n) ∧ ∀ z ∈ k n, z.1 ∈ s ∧ z.2 = f z.1) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x, f x) ∈ k n := by
  let g := hf.mk f
  obtain ⟨t,ht,hmt,ha⟩ := exists_measurable_superset_of_null (ae_iff.mp (hs.and hf.ae_eq_mk))
  let G := {z : X × ℝ | z.1 ∉ t ∧ z.2 = g z.1}
  have hm : MeasurableSet G := (measurable_fst hmt.compl).inter
    (measurableSet_eq_fun measurable_snd (hf.measurable_mk.comp measurable_fst))
  let F (x : X) := (x,f x)
  let ν := μ.map F
  obtain ⟨δ,hd,hs⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  choose k he hc hk using fun n => hm.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν _)
    (ENNReal.coe_pos.mpr (hd n)).ne'
  have bc := ae_eventually_notMem (s := fun n => F ⁻¹' (G \ k n)) (μ := μ) (by
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hs).ne
    rw [← Measure.map_apply_of_aemeasurable (show AEMeasurable F μ from aemeasurable_id.prodMk hf)
        (hm.diff (hc n).measurableSet)]
    exact (hk n).le)
  refine ⟨k, fun n => ⟨hc n, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hn,hzg⟩ := he n hz
    have hh : z.1 ∈ s ∧ f z.1 = g z.1 := by by_contra h; exact hn (ht h)
    exact ⟨hh.1,hzg.trans hh.2.symm⟩
  · have hnt : ∀ᵐ x ∂μ, x ∉ t := by simpa [ae_iff]
    filter_upwards [hnt,hf.ae_eq_mk,bc] with x hx he hv
    filter_upwards [hv] with n hn
    exact of_not_not fun hu => hn ⟨⟨hx,he⟩,hu⟩

/-- Lattice density by interpolation at pairs in a full-measure set. -/
public lemma lattice_dense
    (S : (X → ℝ) → Prop) (hne : ∃ g, S g)
    (join : ∀ g h, S g → S h → S (g ⊔ h)) (meet : ∀ g h, S g → S h → S (g ⊓ h))
    (hf : AEMeasurable f μ) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hint : ∀ x ∈ s, ∀ y ∈ s, ∀ ε : ℝ, 0 < ε →
      ∃ g, S g ∧ ContinuousAt g x ∧ ContinuousAt g y ∧
        f x - ε < g x ∧ g y < f y + ε) :
    ∃ g : ℕ → X → ℝ, (∀ n, S (g n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨k,hk,h⟩ := graphs hf hs
  obtain ⟨δ,-,hd,hδ⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have aux n : ∃ g, S g ∧ ∀ z ∈ k n, dist (g z.1) z.2 ≤ δ n := by
    rcases (k n).eq_empty_or_nonempty with he | hn
    · exact ⟨_,hne.choose_spec,by simp [he]⟩
    refine (sandwich_compact (hk n).1 (hk n).1 hn hn
      (fun (g : Subtype S) z => z.2 - δ n < g.val z.1)
      (fun g z => g.val z.1 < z.2 + δ n) ?_ ?_ ?_).elim ?_
    rotate_left 3
    · rintro g ⟨h₁,h₂⟩
      refine ⟨_,g.prop, fun z hz => ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor
      · linarith [h₁ z hz]
      · linarith [h₂ z hz]
    · exact fun g h => ⟨⟨_,join _ _ g.prop h.prop⟩, fun _ => lt_sup_iff.mpr, fun _ => max_lt⟩
    · exact fun g h => ⟨⟨_,meet _ _ g.prop h.prop⟩, fun _ => lt_min, fun _ => inf_lt_iff.mpr⟩
    · intro x hx y hy
      obtain ⟨hxs,hxe⟩ := (hk n).2 x hx
      obtain ⟨hys,hye⟩ := (hk n).2 y hy
      obtain ⟨g,hg,hcx,hcy,hfx,hfy⟩ := hint _ hxs _ hys _ (hd n)
      rw [← hxe] at hfx
      rw [← hye] at hfy
      refine ⟨⟨_,hg⟩, eventually_nhdsWithin_of_eventually_nhds ?_,
        eventually_nhdsWithin_of_eventually_nhds ?_⟩
      · exact (continuousAt_snd.sub continuousAt_const).eventually_lt
          (hcx.comp continuousAt_fst) hfx
      · exact (hcy.comp continuousAt_fst).eventually_lt
          (continuousAt_snd.add continuousAt_const) hfy
  choose g hg happ using aux
  exact ⟨g,hg,h.mono fun x hx => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hx.mono fun n hn => happ n _ hn) hδ)⟩


@[expose] public section

open Analysis.Langlands.Square

inductive ShadePoly : Profile → Prop
  | tap {p} : IsTap p → ShadePoly p
  | inf {p q} : ShadePoly p → ShadePoly q → ShadePoly (p ⊓ q)

namespace ShadePoly

variable {p q : Profile}

lemma const (c) : ShadePoly (fun _ => c) := .tap (.const c)

lemma reg (h : ShadePoly p) : Reg p := by
  induction h with
  | tap ht => exact ht.reg
  | inf _ _ ih jh => exact ih.inf jh

lemma continuous (h : ShadePoly p) : Continuous p := by
  induction h with
  | tap ht => exact ht.continuous
  | inf _ _ ih jh => exact ih.inf jh

lemma sup (hp : ShadePoly p) (hq : ShadePoly q) : ShadePoly (p ⊔ q) := by
  induction hp with
  | tap ht =>
    induction hq with
    | tap ht' => exact .tap (ht.sup ht')
    | inf _ _ ih jh => rw [sup_inf_left]; exact ih.inf jh
  | inf _ _ ih jh => rw [sup_inf_right]; exact ih.inf jh

lemma pair (p : Profile) (x y : Angle) :
    ∃ q, IsTap q ∧ q x = p x ∧ q y = p y := by
  by_cases h : x.1 = y.1
  · by_cases e : x.2 = y.2
    · rw [Prod.ext h e]
      exact ⟨_,IsTap.const (p y),rfl,rfl⟩
    let c := (p x - p y) / (x.2 - y.2)
    refine ⟨_,.aff (fun _ => c) (fun _ => p y - c * y.2), ?_, by ring⟩
    have hc : c * (x.2 - y.2) = p x - p y := div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    linarith
  exact ⟨_,.aff (fun _ => 0) (fun i => if x.1 = i then p x else p y), by simp, by simp [h]⟩

end ShadePoly

lemma reg_approx {p} (hp : Reg p) {a b} (h : ∀ᵐ x ∂ω, p x ∈ Icc a b) :
    ∃ q : ℕ → Profile, (∀ n, ShadePoly (q n)) ∧ (∀ n x, q n x ∈ Icc a b) ∧
      ∀ᵐ x ∂ω, Tendsto (fun n => q n x) atTop (𝓝 (p x)) := by
  obtain ⟨q,hq,hlim⟩ := lattice_dense ShadePoly ⟨_,.const 0⟩
    (fun _ _ => ShadePoly.sup) (fun _ _ => ShadePoly.inf)
    hp.aestronglyMeasurable.aemeasurable ae_arc (by
      intro x _ y _ ε hε
      obtain ⟨q,hq,hx,hy⟩ := ShadePoly.pair p x y
      exact ⟨q,.tap hq,hq.continuous.continuousAt,hq.continuous.continuousAt,
        by simpa [hx],by simpa [hy]⟩)
  have hab := (h.exists.choose_spec.1.trans h.exists.choose_spec.2)
  refine ⟨_, fun n => ((hq n).sup (.const a)).inf (.const b),fun _ _ =>
    ⟨le_min (le_max_right ..) hab,min_le_right ..⟩, ?_⟩
  filter_upwards [h,hlim] with x hx ht
  rw [← show min (max (p x) a) b = p x by rw [max_eq_left hx.1,min_eq_left hx.2]]
  exact (ht.max tendsto_const_nhds).min tendsto_const_nhds

/-- L² lattice induction. -/
lemma reg_induction (P : Profile → Prop)
    (tap : ∀ p, IsTap p → P p)
    (meet : ∀ p q, Reg p → Reg q → P p → P q → P (p ⊓ q))
    (limit : ∀ p (q : ℕ → Profile), Reg p → (∀ n, Reg (q n)) →
      Tendsto (fun n => ∫ x, (q n x - p x)^2 ∂ω) atTop (𝓝 0) →
        (∀ n, P (q n)) → P p)
    {p} (hp : Reg p) : P p := by
  have onpoly q (h : ShadePoly q) : P q := by
    induction h with
    | tap ht => exact tap _ ht
    | inf h k ih jh => exact meet _ _ h.reg k.reg ih jh
  obtain ⟨b,-,hb⟩ := ae_le_of_memLp_top hp
  obtain ⟨q,hq,hbq,hlim⟩ := reg_approx hp (h := hb.mono fun _ i => abs_le.mp i)
  refine limit p q hp (fun n => (hq n).reg) ?_ (fun n => onpoly _ (hq n))
  rw [← integral_zero Angle ℝ (μ := ω)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (b+b)^2)
  · intro n
    exact (((hq n).continuous.aemeasurable).sub hp.aestronglyMeasurable.aemeasurable).pow_const 2
      |>.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hb] with x hx
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (abs_le.mpr (hbq n x)) hx)) _
  · filter_upwards [hlim] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := p x))).pow 2

open EN

lemma Bank.tendsto_shade (B : Bank) [B.OK] (A : AL) {p} {q : ℕ → Profile}
    (hp : Reg p) (hq : ∀ n, Reg (q n))
    (h : Tendsto (fun n => ∫ x, (q n x - p x)^2 ∂ω) atTop (𝓝 0)) :
    Tendsto (fun n => (B.shade A (q n)).state) atTop (𝓝 (B.shade A p).state) := by
  have hv : Tendsto (fun n => dist (B.shade A (q n)) (B.shade A p) ^ 2)
      atTop (𝓝 0) := by
    simp_rw [B.dist_shade A (hq _) hp]
    simpa using h.const_mul (Real.log (Nat.card A))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using hv.sqrt

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT

