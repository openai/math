module

public import OAI.Probability.Langlands.ReplicaPolar.ReplicaMedian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Simultaneous medians

A family of replica rank problems over a compact evaluation space,
with common join/meet and continuous ranks. Distances between replicas
need not vanish on the diagonal.
-/

@[expose] public section
noncomputable section
namespace OAI.Probability.Langlands
open MeasureTheory Filter Set Topology

structure ReplicaField (Ω X : Type*) [TopologicalSpace Ω] where
  join : X → X → X
  meet : X → X → X
  rank : X → Ω → ℝ
  d : X → X → Ω → ℝ
  continuous : ∀ x, Continuous (rank x)
  bdd : ∃ M, ∀ x e, rank x e ∈ Icc 0 M
  symm : ∀ x y e, d x y e = d y x e
  tri : ∀ x y z e, d x z e ≤ d x y e + d y z e
  submod : ∀ a x y e, d a (meet x y) e + d a (join x y) e ≤ d a x e + d a y e
  d_eq : ∀ x y e, d x y e = 2 * rank (join x y) e - rank x e - rank y e
  rank_add : ∀ x y e, rank (meet x y) e + rank (join x y) e = rank x e + rank y e
  le_join : ∀ x y e, rank x e ≤ rank (join x y) e

namespace ReplicaField

variable {Ω X : Type*} [TopologicalSpace Ω] (R : ReplicaField Ω X)

def g (x y : X) : Ω → ℝ :=
  fun e => (R.d x y e + R.rank x e - R.rank y e) / 2

lemma d_add (x y : X) (e : Ω) : R.g x y e + R.g y x e = R.d x y e := by
  simp only [g, R.symm y x]
  ring

lemma g_nonneg (x y : X) (e : Ω) : 0 ≤ R.g x y e := by
  rw [g, R.symm x y, R.d_eq y x]
  linarith only [R.le_join y x e]

lemma g_tri (x y z : X) (e : Ω) : R.g x z e ≤ R.g x y e + R.g y z e := by
  simp only [g]; linarith only [R.tri x y z e]

lemma continuous_d (x y : X) : Continuous (R.d x y) := by
  rw [funext (R.d_eq x y)]
  exact (((R.continuous _).const_mul _).sub (R.continuous _)).sub (R.continuous _)

lemma continuous_g (x y : X) : Continuous (R.g x y) :=
  (((R.continuous_d x y).add (R.continuous x)).sub (R.continuous y)).div_const _

variable [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

lemma gi (x y : X) : Integrable (R.g x y) μ :=
  (R.continuous_g x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ri (x : X) : Integrable (R.rank x) μ :=
  (R.continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def polar : ReplicaPolar X where
  rank x := ∫ e, R.rank x e ∂μ
  D x y := ∫ e, R.g x y e ∂μ
  lo := R.meet
  hi := R.join
  bounded := by
    obtain ⟨M,hM⟩ := R.bdd
    refine (isCompact_Icc (a := 0) (b := ∫ _ : Ω, M ∂μ)).isBounded.subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨integral_nonneg (fun e => (hM x e).1),
      integral_mono (R.ri μ x) (integrable_const M) (fun e => (hM x e).2)⟩
  nonneg x y := integral_nonneg (R.g_nonneg x y)
  tri x y z := by
    rw [← integral_add (R.gi μ x y) (R.gi μ y z)]
    exact integral_mono (R.gi μ x z) ((R.gi μ x y).add (R.gi μ y z)) (R.g_tri x y z)
  balance x y := by
    rw [← integral_sub (R.ri μ x) (R.ri μ y), ← integral_sub (R.gi μ x y) (R.gi μ y x)]
    congr 1; funext e; rw [g, g, R.symm x y]; ring
  lo_eq x y := by
    rw [← integral_sub (R.ri μ x) (R.gi μ x y)]
    congr 1; funext e; rw [g, R.d_eq]
    linarith only [R.rank_add x y e]
  hi_eq x y := by
    rw [← integral_add (R.ri μ y) (R.gi μ x y)]
    congr 1; funext e; rw [g, R.d_eq]; ring

private lemma sub_left (x y a : X) :
    (R.polar μ).D (R.meet x y) a + (R.polar μ).D (R.join x y) a ≤
      (R.polar μ).D x a + (R.polar μ).D y a := by
  simp only [polar]
  rw [← integral_add (R.gi μ _ _) (R.gi μ _ _), ← integral_add (R.gi μ _ _) (R.gi μ _ _)]
  refine integral_mono ((R.gi μ _ _).add (R.gi μ _ _)) ((R.gi μ _ _).add (R.gi μ _ _)) fun e => ?_
  simp only [g]
  rw [R.symm _ a, R.symm (R.join _ _) a, R.symm x a, R.symm y a]
  linarith only [R.submod a x y e, R.rank_add x y e]

private lemma sub_right (x y a : X) :
    (R.polar μ).D a (R.meet x y) + (R.polar μ).D a (R.join x y) ≤
      (R.polar μ).D a x + (R.polar μ).D a y := by
  simp only [polar]
  rw [← integral_add (R.gi μ _ _) (R.gi μ _ _), ← integral_add (R.gi μ _ _) (R.gi μ _ _)]
  refine integral_mono ((R.gi μ _ _).add (R.gi μ _ _)) ((R.gi μ _ _).add (R.gi μ _ _)) fun e => ?_
  simp only [g]
  linarith only [R.submod a x y e, R.rank_add x y e]

lemma d_integral (x y : X) :
    (∫ e, R.d x y e ∂μ) = (R.polar μ).D x y + (R.polar μ).D y x := by
  rw [← funext (R.d_add x y)]
  exact integral_add (R.gi μ x y) (R.gi μ y x)

variable [μ.IsOpenPosMeasure]

omit [CompactSpace Ω] [IsFiniteMeasure μ] in
private lemma le_of_setIntegral {f g : Ω → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s, (∫ e in s, f e ∂μ) ≤ ∫ e in s, g e ∂μ) (x : Ω) :
    f x ≤ g x := by
  by_contra! hx
  have o := isOpen_lt cg cf
  let s := {e | g e < f e}
  have hpos (y : Ω) (hy : y ∈ s) : 0 < (f-g) y := sub_pos.mpr hy
  have h0 : 0 ≤ᵐ[μ.restrict s] (f-g) :=
    (ae_restrict_mem o.measurableSet).mono (fun y hy => (hpos y hy).le)
  have he : Function.support (f-g) ∩ s = s :=
    inter_eq_right.mpr (fun y hy => (hpos y hy).ne')
  have h' := (setIntegral_pos_iff_support_of_nonneg_ae h0
    ((hf.sub hg).integrableOn)).mpr (by rw [he]; exact o.measure_pos μ ⟨x,hx⟩)
  rw [integral_sub' hf.integrableOn hg.integrableOn] at h'
  exact (sub_nonpos.mpr (h s)).not_gt h'

theorem exists_median (a : X) : ∃ v : ℕ → X,
    Tendsto (fun n : ℕ × ℕ => ∫ e, R.d (v n.1) (v n.2) e ∂μ) atTop (𝓝 0) ∧
    ∀ b, Tendsto (fun n => ∫ e, R.d b (v n) e ∂μ) atTop (𝓝 0) →
      ∀ e, R.d b a e ≤ 2 * R.d a a e := by
  let P := R.polar μ
  obtain ⟨v, hv, hc⟩ := P.exists_median a (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  refine ⟨v, ?_, fun b hb => ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := hv (ε/3) (by positivity)
    filter_upwards [eventually_ge_atTop (N,N)] with n hn
    rw [d_integral, Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (P.nonneg ..)
      (P.nonneg ..))]
    exact (add_le_add (hN _ hn.1 _ hn.2) (hN _ hn.2 _ hn.1)).trans_lt (by linarith)
  have di (x y : X) := (R.continuous_d x y).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine le_of_setIntegral μ (R.continuous_d ..) ((R.continuous_d ..).const_mul _)
    (di ..) ((di ..).const_mul _) ?_
  intro s
  rw [integral_const_mul, d_integral, d_integral]
  let Q := R.polar (μ.restrict s)
  have mono (x y) : Q.D x y ≤ P.D x y :=
    setIntegral_le_integral (R.gi μ x y) (Eventually.of_forall (R.g_nonneg x y))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, hn'⟩ := ((hc (ε/5) (by positivity)).and
    (hb.eventually (ge_mem_nhds (show 0 < ε/5 by positivity)))).exists
  rw [d_integral] at hn'
  change P.D b _ + P.D _ b ≤ ε / 5 at hn'
  have h1 := (hn (fun x => Q.D x a) ⟨fun x => Q.nonneg x a, fun x y => R.sub_left _ x y a⟩).1
    (fun x y => (Q.tri x y a).trans (by rw [add_comm]; exact add_le_add le_rfl (mono x y)))
  have h2 := (hn (fun x => Q.D a x) ⟨Q.nonneg a, fun x y => R.sub_right _ x y a⟩).2
    (fun x y => (Q.tri a y x).trans (add_le_add le_rfl (mono y x)))
  change Q.D b a + Q.D a b ≤ _
  linarith only [h1, h2, Q.tri b (v n) a, Q.tri a (v n) b, mono b (v n), mono (v n) b, hn']

end ReplicaField
end OAI.Probability.Langlands
