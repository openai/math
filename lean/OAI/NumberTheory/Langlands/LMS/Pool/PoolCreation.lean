module

public import OAI.NumberTheory.Langlands.LMS.Controlled.Control
public import OAI.NumberTheory.Langlands.LMS.Pool
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Closing a measurable family

Use family theory to obtain closure under grading and lattice operations,
retaining measurable distance. Close under a.e. limits (iteration by
an inductive predicate), then cut down to finite second moment.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology
open scoped NNReal

namespace Pool

variable {Ω : Type*} [MeasurableSpace Ω]

section

variable {μ : Measure Ω}
  {X Y Z : Ω → Type*}
  [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)] [∀ i, MetricSpace (Z i)]
  {x : ∀ i, X i} {y : ∀ i, Y i}

inductive HullAE (μ : Measure Ω) (P : ((i : Ω) → X i) → Prop) :
    ((i : Ω) → X i) → Prop where
  | base {x : ∀ i, X i} : P x → HullAE μ P x
  | limit {x : ∀ i, X i} (y : ℕ → ∀ i, X i) :
      (∀ n, HullAE μ P (y n)) →
      (∀ᵐ i ∂μ, Tendsto (fun n => y n i) atTop (𝓝 (x i))) →
      HullAE μ P x

lemma HullAE.image {P Q} (hx : HullAE μ P x) (hy : HullAE μ Q y)
    (φ : (i : Ω) → X i → Y i → Z i)
    (hc : ∀ i, Continuous (Function.uncurry (φ i)))
    {R : ((i : Ω) → Z i) → Prop}
    (h : ∀ x y, P x → Q y → R (fun i => φ i (x i) (y i))) :
    HullAE μ R (fun i => φ i (x i) (y i)) := by
  induction hx with
  | limit x' _ hl ih =>
    refine .limit _ ih (hl.mono fun i hi => ?_)
    exact ((hc i).tendsto _).comp (hi.prodMk_nhds tendsto_const_nhds)
  | base hx =>
    induction hy with
    | limit y' _ hl ih =>
      refine .limit _ ih (hl.mono fun i hi => ?_)
      exact ((hc i).tendsto _).comp (tendsto_const_nhds.prodMk_nhds hi)
    | base hy => exact .base (h _ _ hx hy)

lemma HullAE.aemeasurable {f : Ω → ℝ} (h : HullAE μ (fun x => AEMeasurable x μ) f) :
    AEMeasurable f μ := by
  induction h with
  | base h => exact h
  | limit _ _ hl ih => exact aemeasurable_of_tendsto_metrizable_ae _ ih hl

end

variable {C : Ac} [Tensor C] [Rows C]

structure Seed (μ : Measure Ω) (L : Ω → LMS C) extends Family L where
  full : toFamily.Full
  measurable : ReadDist (fun x => AEMeasurable x μ) toFamily
  rank {A} {f : ∀ i, L i A} : has f → AEMeasurable (fun i => rk (f i)) μ

namespace Seed

variable {μ : Measure Ω} {L : Ω → LMS C} (G : Seed μ L)
  {A B D : Row C} {f g : ∀ i, L i A} {k : ∀ i, L i B}

lemma meas_dist (hf : HullAE μ G.has f) (hg : HullAE μ G.has g) :
    AEMeasurable (fun i => dist (f i) (g i)) μ :=
  HullAE.aemeasurable
    (hf.image hg (fun _ => dist) (fun _ => continuous_dist)
      fun _ _ hx hy => G.measurable hx hy)

lemma meas_rk (hf : HullAE μ G.has f) : AEMeasurable (fun i => rk (f i)) μ :=
  HullAE.aemeasurable
    (hf.image hf (fun _ x _ => rk x) (fun _ => BTMetric.continuous_rk.comp continuous_fst)
      fun _ _ hx _ => G.rank hx)

structure Good (f : ∀ i, L i A) : Prop where
  hull : HullAE μ G.has f
  mem : MemLp (fun i => dist (f i) 0) 2 μ

lemma good (hf : HullAE μ G.has f) (hi : Integrable (fun i => dist (f i) 0 ^ 2) μ) :
    G.Good f :=
  ⟨hf, (memLp_two_iff_integrable_sq
    (G.meas_dist hf (.base (G.zero A))).aestronglyMeasurable).mpr hi⟩

lemma int_dist_sq (hf : G.Good f) (hg : G.Good g) :
    Integrable (fun i => dist (f i) (g i) ^ 2) μ := by
  apply MemLp.integrable_sq
  refine (hf.mem.add hg.mem).mono'
    (G.meas_dist hf.hull hg.hull).aestronglyMeasurable (.of_forall fun i => ?_)
  simpa only [Real.norm_of_nonneg dist_nonneg, Pi.add_apply] using dist_triangle_right (f i) (g i) 0

variable [IsProbabilityMeasure μ]

lemma int_rk (hf : G.Good f) : Integrable (fun i => rk (f i)) μ :=
  (hf.mem.integrable (by norm_num)).mono'
    (G.meas_rk hf.hull).aestronglyMeasurable (.of_forall fun i => by
      simpa using BTMetric.abs_rk_sub_le_dist (f i) 0)

lemma op {φ : (S : LMS C) → S A → S B → S D} (hc : Controlled φ)
    (h : ∀ x y, G.has x → G.has y → G.has (fun i => φ (L i) (x i) (y i)))
    (hf : G.Good f) (hk : G.Good k) :
    G.Good (fun i => φ (L i) (f i) (k i)) := by
  rcases hc with ⟨⟨K, hl⟩, c, hz⟩
  have hh := hf.hull.image hk.hull (fun i => φ (L i)) (fun _ => (hl _).continuous) h
  refine ⟨hh, ?_⟩
  refine (((hf.mem.add hk.mem).const_mul (K : ℝ)).add (memLp_const c)).mono'
    (G.meas_dist hh (.base (G.zero D))).aestronglyMeasurable (.of_forall fun i => ?_)
  simp only [Real.norm_of_nonneg dist_nonneg, Pi.add_apply]
  refine (dist_triangle _ (φ (L i) 0 0) _).trans (add_le_add ?_ (hz _))
  apply le_trans ((hl _).dist_le_mul (f i, k i) (0,0))
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  rw [Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

def pool : Pool μ L where
  has := G.Good
  zero A := G.good (.base (G.zero A)) (by simp)
  shift hf t := G.op (.shift _ t) (fun _ _ h _ => G.shift h t) hf hf
  act hf e := G.op (.act e) (fun _ _ h _ => G.act h e) hf hf
  sum hf hk h := G.op (.sum h) (fun _ _ hx hy => G.sum hx hy h) hf hk
  mul := G.op (.mul ..) (fun _ _ => G.mul)
  sup := G.op (.sup _) (fun _ _ => G.full.sup)
  inf := G.op (.inf _) (fun _ _ => G.full.inf)
  proj h _ hf := G.op (.proj h) (fun _ _ hx _ => G.full.proj h hx) hf hf
  int_dist_sq := G.int_dist_sq
  int_rk := G.int_rk
  closed hx hl := G.good (.limit _ (fun n => (hx n).hull) hl)

end Seed

lemma readable (μ : Measure Ω) : Readable (fun x => AEMeasurable x μ) where
  const _ := aemeasurable_const
  op _ hc _ _ hx hy := hc.measurable.comp_aemeasurable (hx.prodMk hy)
  lim hx hl := aemeasurable_of_tendsto_metrizable_ae _ hx (.of_forall hl)

universe u v

theorem create [FamilyTheory.{u,v}]
    {C : Ac.{u}} [Tensor C] [Rows C]
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → LMS C} {P} (h : AggregateInputs μ L P) :
    ∃ G : Pool μ L, ∀ ⦃A f⦄, P A f → G.has f := by
  let F : Family L := {
    has := P _
    zero := h.zero
    shift := h.shift
    act hf e := h.act e hf
    sum hf hk p := h.sum p hf hk
    mul := h.mul
  }
  have hd : ReadDist (fun x => AEMeasurable x μ) F := by
    intro A x y hx hy
    simpa only [Real.sqrt_sq dist_nonneg] using (h.integrable_dist_sq hx hy).aemeasurable.sqrt
  obtain ⟨G, hle, hfull, hm, hr⟩ := FamilyTheory.extend F _ (readable μ) hd
  let g : Seed μ L := ⟨G, hfull, hm, @hr⟩
  exact ⟨g.pool, fun A _ hf => g.good (.base (hle hf)) (h.integrable_dist_sq hf (h.zero A))⟩

end Pool

end OAI.NumberTheory.Langlands.LMS
