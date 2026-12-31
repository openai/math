module

public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Extend ideal assignments in L¹

Also positive compact-test approximation with support off 1 for measures
which may be infinite near 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open _root_.MeasureTheory Set Topology Filter Function

variable {X : Type*} [One X] [TopologicalSpace X]

/-- Nonnegative continuous compact test away from 1. -/
structure ConeTest (f : X → ℝ) : Prop where
  nonneg : 0 ≤ f
  continuous : Continuous f
  compact : HasCompactSupport f
  away : 1 ∉ tsupport f

namespace ConeTest
variable {f g : X → ℝ}

theorem mono_support (hf : ConeTest f) (hg : Continuous g) (nn : 0 ≤ g)
    (sub : support g ⊆ support f) : ConeTest g where
  nonneg := nn
  continuous := hg
  compact := hf.compact.of_isClosed_subset isClosed_closure (closure_mono sub)
  away hx := hf.away (closure_mono sub hx)

theorem mono (hf : ConeTest f) (hg : Continuous g) (nn : 0 ≤ g)
    (sub : g ≤ f) : ConeTest g :=
  hf.mono_support hg nn fun x hx => ((nn x).lt_of_ne (Ne.symm hx)).trans_le (sub x) |>.ne'

theorem add (hf : ConeTest f) (hg : ConeTest g) : ConeTest (f + g) where
  nonneg := add_nonneg hf.nonneg hg.nonneg
  continuous := hf.continuous.add hg.continuous
  compact := hf.compact.add hg.compact
  away hx := (tsupport_add f g hx).elim hf.away hg.away

theorem sub (hf : ConeTest f) (hg : ConeTest g) (h : g ≤ f) : ConeTest (f - g) :=
  hf.mono (hf.continuous.sub hg.continuous) (sub_nonneg.mpr h)
    (sub_le_self _ hg.nonneg)

theorem sup (hf : ConeTest f) (hg : ConeTest g) : ConeTest (f ⊔ g) :=
  (hf.add hg).mono (hf.continuous.sup hg.continuous)
    (hf.nonneg.trans le_sup_left) (sup_le (le_add_of_nonneg_right hg.nonneg)
      (le_add_of_nonneg_left hf.nonneg))

end ConeTest

open ArithmeticIntersections.Arith
variable [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X}

theorem ConeTest.cone {f : X → ℝ} (h : ConeTest f) (hμ : FiniteOffOne μ) :
    InCone μ f :=
  ⟨h.nonneg, hμ.integrable h.continuous h.compact h.away⟩
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem FiniteOffOne.approx_cone (hμ : FiniteOffOne μ)
    {f : X → ℝ} (hf : InCone μ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, ConeTest g ∧ ∫ x, ‖g x - f x‖ ∂μ ≤ ε := by
  classical
  let Y : Set X := {1}ᶜ
  have hY : IsOpen Y := isClosed_singleton.isOpen_compl
  let i := (Subtype.val : Y → X)
  let v := μ.comap i
  have lcs : LocallyCompactSpace Y := hY.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts v := hμ.comap
  have k : v.map i = μ := hμ.map_comap
  have fi : Integrable f (v.map i) := k.symm ▸ hf.integrable
  have j : Integrable (f ∘ i) v :=
    (integrable_map_measure fi.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp fi
  obtain ⟨b, kb, d, cb, ib⟩ := j.exists_hasCompactSupport_integral_sub_le hε
  let g (x : X) : ℝ := if h : x ∈ Y then max (b ⟨x, h⟩) 0 else 0
  have y (x : Y) : g x = max (b x) 0 := dite_eq_left x.2
  let K := i '' tsupport b
  have kK : IsCompact K := kb.image continuous_subtype_val
  have nz : 1 ∉ K := by
    rintro ⟨x, _, h⟩
    exact x.prop h
  have su : support g ⊆ K := by
    intro x hx
    simp only [mem_support, g] at hx
    split at hx
    · rename_i h
      exact ⟨⟨x, h⟩, subset_tsupport _ (fun e => hx (max_eq_right e.le)), rfl⟩
    · exact (hx rfl).elim
  have tk : tsupport g ⊆ K := closure_minimal su kK.isClosed
  have hg : ConeTest g := by
    refine ⟨fun x => ?_, continuous_iff_continuousAt.mpr ?_,
      kK.of_isClosed_subset isClosed_closure tk, fun h => nz (tk h)⟩
    · dsimp [g]
      split
      · exact le_max_right ..
      · exact le_rfl
    intro x
    by_cases hx : x = 1
    · subst x
      apply continuousAt_const (y := (0:ℝ)) |>.congr
      filter_upwards [kK.isClosed.isOpen_compl.mem_nhds nz] with z hz
      exact Eq.symm (not_ne_iff.mp (fun h => hz (su h)))
    · have : ContinuousOn g Y := by
        rw [continuousOn_iff_continuous_domRestrict,
          show Y.domRestrict g = fun x => max (b x) 0 from funext y]
        exact cb.max continuous_const
      exact this.continuousAt (hY.mem_nhds hx)
  refine ⟨g, hg, ?_⟩
  have ig : Integrable g (v.map i) := k.symm ▸ (hg.cone hμ).integrable
  change ∫ x, ‖(g - f) x‖ ∂μ ≤ ε
  rw [← k, integral_map measurable_subtype_coe.aemeasurable
    ((ig.aestronglyMeasurable.sub fi.aestronglyMeasurable).norm)]
  have ig' := (integrable_map_measure ig.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).mp ig
  refine le_trans (integral_mono ((ig'.sub j).norm) ((j.sub ib).norm) ?_) d
  intro x
  change ‖g x - f x‖ ≤ ‖f x - b x‖
  rw [norm_sub_rev, y]
  rcases le_total (b x) 0 with h|h
  · rw [max_eq_right h, sub_zero, Real.norm_of_nonneg (hf.nonneg _)]
    exact le_trans (show f x ≤ f x - b x by linarith) (le_abs_self _)
  · rw [max_eq_left h]
theorem FiniteOffOne.approx_seq (hμ : FiniteOffOne μ)
    {f : X → ℝ} (hf : InCone μ f) :
    ∃ g : ℕ → X → ℝ, (∀ n, ConeTest (g n)) ∧
      Tendsto (fun n => ∫ x, ‖g n x - f x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨a, _, ha, m⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose g h d using fun n => hμ.approx_cone hf (ha n)
  exact ⟨g, h, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) d⟩

namespace ArithmeticIntersections.Arith
variable {R : Arith}
open scoped ENNReal

/-- Extend a preliminary ideal construction on `ConeTest`. -/
theorem exists_idealLaw [IdealMetric R] [CompleteSpace (Ideal R)] (hμ : FiniteOffOne μ)
    (j : (X → ℝ) → Ideal R)
    (ma : ∀ f, ConeTest f → (j f).mass = ∫ x, f x ∂μ)
    (ad : ∀ f g, ConeTest f → ConeTest g → j (f + g) = j f * j g) :
    ∃ I, IdealLaw μ I ∧ ∀ f, ConeTest f → I f = j f := by
  have mo {f g : X → ℝ} (hf : ConeTest f) (hg : ConeTest g) (le : f ≤ g) :
      j g ≤ j f := by
    rw [← add_sub_cancel f g, ad _ _ hf (hg.sub hf le)]
    exact Ideal.mul_le_left _ _
  have con {f g : X → ℝ} (hf : ConeTest f) (hg : ConeTest g) :
      edist (j f) (j g) ≤ ENNReal.ofReal (∫ x, ‖f x - g x‖ ∂μ) :=
    IdealLaw.contract_aux (hf.cone hμ) (hg.cone hμ) _ _ (j (f ⊔ g))
      (mo hf (hf.sup hg) le_sup_left) (mo hg (hf.sup hg) le_sup_right)
      (ma _ hf) (ma _ hg) (ma _ (hf.sup hg))
  let d (f g : X → ℝ) := ∫ x, ‖f x - g x‖ ∂μ
  have key {f g k : X → ℝ} (hf : InCone μ f) (hg : ConeTest g) (hk : ConeTest k) :
      edist (j g) (j k) ≤ ENNReal.ofReal (d g f + d k f) := by
    have ig := (hg.cone hμ).integrable
    have ik := (hk.cone hμ).integrable
    refine (con hg hk).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (integral_add (ig.sub hf.integrable).norm (ik.sub hf.integrable).norm).le
    refine integral_mono ((ig.sub ik).norm)
      (((ig.sub hf.integrable).norm).add (ik.sub hf.integrable).norm) ?_
    intro x
    change ‖g x - k x‖ ≤ ‖g x - f x‖ + ‖k x - f x‖
    rw [← sub_sub_sub_cancel_right (g x) (k x) (f x)]
    exact norm_sub_le ..
  have ex (f : X → ℝ) (hf : InCone μ f) :
      ∃ a, ∀ g, ConeTest g → edist (j g) a ≤ ENNReal.ofReal (d g f) := by
    obtain ⟨k, hk, dk⟩ := hμ.approx_seq hf
    change Tendsto (fun n => d (k n) f) atTop (𝓝 0) at dk
    have c : CauchySeq (fun n => j (k n)) := by
      have l : Tendsto (fun p : ℕ × ℕ =>
          ENNReal.ofReal (d (k p.1) f + d (k p.2) f)) atTop (𝓝 0) := by
        rw [← prod_atTop_atTop_eq]
        simpa only [zero_add, ENNReal.ofReal_zero, Function.comp_def] using ENNReal.tendsto_ofReal
          ((dk.comp tendsto_fst).add (dk.comp tendsto_snd))
      rw [EMetric.cauchySeq_iff]
      intro ε he
      obtain ⟨p, h⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds he))
      refine ⟨max p.1 p.2, fun m hm n hn => lt_of_le_of_lt (key hf (hk _) (hk _))
        (h (m, n) ⟨(le_max_left ..).trans hm, (le_max_right ..).trans hn⟩)⟩
    obtain ⟨a, t⟩ := cauchySeq_tendsto_of_complete c
    refine ⟨a, fun g hg => ?_⟩
    rw [← add_zero (d g f)]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.edist t)
      (ENNReal.tendsto_ofReal (tendsto_const_nhds.add dk)) (fun n => key hf hg (hk n))
  choose! I bound using ex
  have ten {f : X → ℝ} (hf : InCone μ f)
      (k : ℕ → X → ℝ) (hk : ∀ n, ConeTest (k n))
      (dk : Tendsto (fun n => d (k n) f) atTop (𝓝 0)) :
      Tendsto (fun n => j (k n)) atTop (𝓝 (I f)) := by
    have t := ENNReal.tendsto_ofReal dk
    rw [ENNReal.ofReal_zero] at t
    exact tendsto_iff_edist_tendsto_0.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds t (fun _ => zero_le) (fun n => bound f hf _ (hk n)))
  refine ⟨I, ⟨?_, ?_⟩, ?_⟩
  · intro f g hf hg
    obtain ⟨u, hu, du⟩ := hμ.approx_seq hf
    obtain ⟨v, hv, dv⟩ := hμ.approx_seq hg
    refine tendsto_nhds_unique (ten (hf.add hg) (fun n => u n + v n)
      (fun n => (hu n).add (hv n)) ?_) (((ten hf u hu du).mul
        (ten hg v hv dv)).congr fun n => (ad _ _ (hu n) (hv n)).symm)
    have t := du.add dv
    rw [zero_add] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    have iu := ((hu n).cone hμ).integrable
    have iv := ((hv n).cone hμ).integrable
    have i₁ := (iu.sub hf.integrable).norm
    have i₂ := (iv.sub hg.integrable).norm
    refine le_trans ?_ (integral_add i₁ i₂).le
    refine integral_mono (((iu.add iv).sub (hf.integrable.add hg.integrable)).norm)
      (i₁.add i₂) ?_
    intro x
    change ‖u n x + v n x - (f x + g x)‖ ≤ ‖u n x - f x‖ + ‖v n x - g x‖
    rw [add_sub_add_comm]
    exact norm_add_le ..
  · intro f hf
    obtain ⟨u, hu, du⟩ := hμ.approx_seq hf
    refine tendsto_nhds_unique ((Ideal.continuous_mass.tendsto _).comp
      (ten hf u hu du)) (tendsto_iff_dist_tendsto_zero.mpr ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds du (fun _ => dist_nonneg) ?_
    intro n
    change dist (j (u n)).mass _ ≤ _
    rw [ma _ (hu n), dist_eq_norm_sub,
      ← integral_sub ((hu n).cone hμ).integrable hf.integrable]
    exact norm_integral_le_integral_norm _
  · intro f hf
    have b := bound f (hf.cone hμ) f hf
    rw [show d f f = 0 by simp [d], ENNReal.ofReal_zero] at b
    exact (edist_eq_zero.mp (le_antisymm b zero_le)).symm

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
