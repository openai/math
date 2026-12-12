module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.UpperEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.Edge
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Expected switch volumes

Rational branches. Includes orientation check (cf. RationalTests.Weight,
FieldComparison.Chimney, InfinitePlace sum_mult_eq).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open NumberField ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice
open GHZ (Tile Bin)
open SectorLimits (heat tray FiniteEdge)
open scoped Classical

variable {X : Type} [Fintype X] [Nonempty X] {v : RPlace} {p q : Tile X}

variable (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) (m : Mount v)

lemma ask_nonneg (hp : Gleam m.fire p) {t : ℝ} (Q : Warm v t) :
    0 ≤ ask p q a d s m Q :=
  (hp.vol (m.wheel Q d) (.refl _)).symm.trans_le (bid_lower ..)

variable [FiniteEdge]

section

variable (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat)
include hp hq
variable {t : ℝ}

lemma bid_heat (o : Wheel) {Q : Warm v o.t} (h : Matches o.fire o.price Q) :
    bid p q a s o = heat (a.gen p q) (a.score p q s) o.side Q := by
  let c (j : a.dst.port) := cash o.fire (a.score p q s j / o.t)
  have hn (j) : c j ≠ 0 := cash_ne _ _
  have hc : a.dst.net.At a.y c :=
    (tag_at p q a s).then_apply (fun x => cash o.fire (x / o.t))
  rw [bid, show ticker p q a o.fire o.t s = tray (a.gen p q) c hn from
    GHZ.gen_ext rfl (heq_of_eq (Matrix.ext (ticker_mat _ _ _ _ _ _)))]
  apply (FiniteEdge.local_edge _ (inMat_bin hp hq a) _ (a.isScore p q s)).realize
    o h c hc.pure hn
  intro j
  rw [show o.v (c j) = Real.exp _ from v_cash .., Real.log_exp,
    mul_div_cancel₀ _ o.t_pos.ne']

lemma ask_heat :
    (ask p q a d s m : Warm v t → ℝ) =
      heat (a.gen p q) (a.score p q s) d :=
  funext fun Q => bid_heat a s hp hq (m.wheel Q d) (m.agrees Q)

lemma ask_measurable :
    Measurable (ask p q a d s m : Warm v t → ℝ) := by
  rw [ask_heat a d s m hp hq]
  exact (FiniteEdge.local_edge _ (inMat_bin hp hq a) _ (a.isScore p q s)).measurable ..

lemma ask_bound : ∃ C, ∀ Q : Warm v t, |ask p q a d s m Q| ≤ C := by
  rw [ask_heat a d s m hp hq]
  exact (FiniteEdge.local_edge _ (inMat_bin hp hq a) _ (a.isScore p q s)).bounded ..

lemma ask_integrable {Y : Type*} [MeasurableSpace Y] {f : Y → Warm v t}
    (hf : Measurable f) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (fun y => ask p q a d s m (f y)) μ := by
  obtain ⟨C,h⟩ := ask_bound (t := t) a d s m hp hq
  exact (integrable_const C).mono'
    ((ask_measurable _ _ _ _ hp hq).comp hf).aestronglyMeasurable
    (.of_forall fun _ => h _)

end

section
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}

lemma mean_sky (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat)
    (D : Roof K S) (hv : v ∈ S) {t} (ht : 0 < t) :
    mean p q a d s m D hv ht =
      ∫ σ, ∫ Q, ask p q a d s m Q ∂((D.sheet t ht).law v hv σ) ∂(sky K v) :=
  Measure.integral_compProd
    (ask_integrable a d s m hp hq measurable_snd ((D.sheet t ht).joint v hv))

lemma mean_retune [PresentationLaws] (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat)
    (D : Roof K S) (hv : v ∈ S) {t} (ht : 0 < t)
    (b : Bin p.gen.portLayout q.gen.portLayout) :
    mean p q a d s m D hv ht - mean p q b d s m D hv ht ≤
      4 * (2 * max a.dst.rad b.dst.rad + t) := by
  rw [mean, mean, ← integral_sub (ask_integrable _ _ _ _ hp hq measurable_snd _)
    (ask_integrable _ _ _ _ hp hq measurable_snd _)]
  refine le_of_le_of_eq
    (integral_mono_ae ?_ (integrable_const (4 * (2 * max a.dst.rad b.dst.rad + t))) (.of_forall fun z =>
      le_of_abs_le (bid_retag p q a b s (m.wheel z.2 d))))
    (integral_eq_const (.of_forall fun _ => rfl))
  exact (ask_integrable _ _ _ _ hp hq measurable_snd _).sub
    (ask_integrable _ _ _ _ hp hq measurable_snd _)

omit [FiniteEdge] in
lemma ask_upper [Slate] (D : Roof K S)
    (hp : Gleam m.fire p) (hq : Gleam m.fire q)
    {t} {Q : Warm v t} (h : Cool D Q) :
    ask p q a d s m Q ≤ a.ice p q s D.bench.z d + t := by
  have w : Skirt _ _ _ _ := Matches.skirt D (m.wheel Q d) (m.agrees Q) h
  have u := (w.canopy D.bench.tight hp.rat hq.rat hp.shines hq.shines a s).switch
  refine u.trans (add_le_add le_rfl ?_)
  have ht : 0 < t := (m.wheel Q d).t_pos
  change fluid m.fire (t/2 * Real.log 2) ≤ t
  cases m.fire <;> simp only [fluid]
  · nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · exact ht.le

lemma mean_upper [Slate] (D : Roof K S) (hv : v ∈ S)
    (hp : Gleam m.fire p) (hq : Gleam m.fire q)
    {t} (ht : 0 < t) :
    mean p q a d s m D hv ht ≤ a.ice p q s D.bench.z d + t :=
  le_of_le_of_eq
    (integral_mono_ae (ask_integrable a d s m hp.rat hq.rat measurable_snd _)
      (integrable_const _)
      (((D.sheet t ht).ae_support v hv).mono fun _ h =>
        ask_upper a d s m D hp hq (Cool.of_supported h)))
    (integral_eq_const (.of_forall fun _ => rfl))

omit [FiniteEdge] in
lemma mean_nonneg (D : Roof K S) (hv : v ∈ S)
    (hp : Gleam m.fire p) {t} (ht : 0 < t) :
    0 ≤ mean p q a d s m D hv ht :=
  integral_nonneg fun _ => ask_nonneg a d s m hp _

end

lemma ask_conjugate (m : Mount none)
    (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat)
    {t : ℝ} (Q : Thermal t) :
    ask p q a d s m Q.conjugate = ask p q a d s m Q := by
  nth_rw 1 [ask_heat a d s m hp hq]
  refine (bid_heat a s hp hq (m.wheel Q d) (v := none) (Q := Q.conjugate) ?_).symm
  intro Y _ _ L x
  refine (m.agrees Q L x).trans ?_
  change Thermal.ρ Q L _ = Thermal.ρ Q.conjugate L _
  rw [Thermal.conjugate_ρ]
  exact congrArg _ (funext fun _ => (map_ratCast (starRingEnd ℂ) _).symm)

lemma mean_orient (m : Mount none)
    (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat)
    {K : Type} [Field K] [NumberField K] {S}
    (D : Roof K S) {t} (ht : 0 < t)
    (emb : InfinitePlace K → (K →+* ℂ)) (he : ∀ v, InfinitePlace.mk (emb v) = v) :
    let F := D.sheet t ht
    mean p q a d s m D F.arch ht =
      ∑ v : InfinitePlace K, ((v.mult : ℝ) / Module.finrank ℚ K) *
        ∫ Q, ask p q a d s m Q ∂(F.law none F.arch (emb v)) := by
  intro F
  let cost := ask p q a d s m (t := t)
  let av (σ : K →+* ℂ) := ∫ Q, cost Q ∂(F.law none F.arch σ)
  have even σ : av (mirror σ) = av σ := by
    unfold av
    rw [← F.mirror, integral_map Thermal.continuous_conjugate.measurable.aemeasurable
      (ask_measurable a d s m hp hq).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun Q => ask_conjugate a d s m hp hq Q)
  have e : mean p q a d s m D F.arch ht = ∫ σ, av σ ∂(sky K none) :=
    mean_sky a d s m hp hq D F.arch ht
  rw [e, integral_sky none av, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Embeddings.card, ← Finset.sum_fiberwise _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => av (emb v)) (fun σ h => ?_),
    Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  · change _ = _ * av (emb v)
    ring
  rcases InfinitePlace.mk_eq_iff.mp (((Finset.mem_filter.mp h).2).trans (he v).symm) with h|h
  · rw [h]
  rw [← h]
  exact (even _).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
