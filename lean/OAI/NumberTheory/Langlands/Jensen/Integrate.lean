module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Jensen.Spread
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.WPSHIntegral
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Evaluated to ordinary joint Jensen

Pass scalar inequalities by integration, disintegrating the fixed
data in the expressions too. This needs equicontinuity and local
bounds, but only on variations; any static terms are harmless.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack BLine MeasureTheory Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U : Set (BLine K)} {E : Type*} [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]
  {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {L : E → LMS C}
  {m : (e : E) → Gens (L e) K} {g : Gens S K}

private lemma dist_le {d : S.Disintegration μ L}
    {x y : S A} {f f' : (e : E) → L e A}
    (hx : d.Rel x f) (hy : d.Rel y f') {r : ℝ}
    (h : ∀ e, dist (f e) (f' e) ≤ r) :
    dist x y ≤ r := by
  obtain ⟨e,_⟩ := (ae_of_all μ h).exists
  have hr : 0 ≤ r := dist_nonneg.trans (h e)
  refine le_of_sq_le_sq ?_ hr

  rw [← hx.integral_dist_sq hy]
  exact (integral_mono (hx.integrable_dist_sq hy) (integrable_const (r^2))
    (fun e => pow_le_pow_left₀ dist_nonneg (h e) 2)).trans (by simp)

variable [IsAlgClosed K]

lemma Spread.reg {d : S.Disintegration μ L} {x : K → S A}
    {f : (e : E) → K → L e A} (hf : Spread U f)
    (hr : ∀ z, d.Rel (x z) (fun e => f e z)) : RegOn U x where
  cont z hz := Metric.tendsto_nhds.mpr (fun ε hε =>
    (hf.small z hz _ (half_pos hε)).mono fun y h =>
      (dist_le (hr y) (hr z) h).trans_lt (half_lt_self hε))
  bounded q hq := by
    obtain ⟨M,hm⟩ := hf.range q hq
    obtain ⟨V,hv,W,hw,h⟩ := mem_prod_iff.mp hm
    obtain ⟨z,hz⟩ := Filter.nonempty_of_mem hw
    exact ⟨M + dist (x z) 0, Eventually.mono (show ∀ᶠ y in q.cn, y ∈ V from hv) fun y hy =>
      (dist_triangle _ _ _).trans (add_le_add
        (dist_le (hr y) (hr z) (h (a := (y,z)) ⟨hy,hz⟩)) le_rfl)⟩

variable [CompleteSpace K]

private lemma integrate {f : E → K → ℝ} {a : K → ℝ}
    (hU : IsOpen U) (hf : Spread U f)
    (hw : ∀ e, WPSHOn U (f e))
    (ha : ∀ z, LMS.Average μ (a z) (fun e => f e z)) : WPSHOn U a := by

  rw [show a = fun z => ∫ e, f e z ∂μ from funext fun z => (ha z).integral_eq.symm]
  exact fun q hq => wpshAt_integral (hU.mem_nhds hq) hw (fun z => (ha z).integrable)
    (hf.range q hq) hf.small

private lemma harm {f : E → K → ℝ} {a : K → ℝ}
    (hU : IsOpen U) (hf : Spread U f)
    (hw : ∀ e, HarmOn U (f e))
    (ha : ∀ z, LMS.Average μ (a z) (fun e => f e z)) : HarmOn U a :=
  (integrate hU hf (fun e => (hw e).wpshOn) ha).harmOn <|
    integrate (f := fun e z => -f e z) (μ := μ) hU
      (hf.of_le (fun _ _ _ => by simp))
      (fun e => (hw e).neg.wpshOn)
      (fun z => ⟨(ha z).integrable.neg, by rw [integral_neg, (ha z).integral_eq]⟩)

lemma On.of_disintegrated (hU : IsOpen U) (d : S.Disintegration μ L)
    (hon : ∀ e, On (L e) U (m e))
    (hg : ∀ {A} {x}, x ∈ g A →
      ∃ f : (e : E) → K → L e A,
        Spread U f ∧ (∀ e, MarkOn (L e) U (m e) (f e)) ∧
        ∀ z, d.Rel (x z) (fun e => f e z)) :
    On S U g where
  reg hx :=
    let ⟨_,hf,_,hr⟩ := hg hx
    hf.reg hr
  rank hx :=
    let ⟨_,hf,hm,hr⟩ := hg hx
    harm hU hf.rank (fun e => (hm e).rank hU (hon e)) (fun z => (hr z).avg_rk)

  test {p} hp {A} {x} hx y := by
    obtain ⟨V,hv,hx'⟩ := hx.exists_nhds
    let W := interior (V ∩ U)
    have hpw : p ∈ W := mem_interior_iff_mem_nhds.mpr (inter_mem hv (hU.mem_nhds hp))
    have hwu : W ⊆ U := interior_subset.trans Set.inter_subset_right
    have aux : ∀ {A} {x : K → S A}, Expr S (HarmOn W) g x →
        ∃ f : (e : E) → K → L e A,
          Spread W f ∧ (∀ e, MarkOn (L e) W (m e) (f e)) ∧
          ∀ z, d.Rel (x z) (fun e => f e z) := by
      intro _ _ he
      induction he with
      | var h =>
        obtain ⟨_,hf,hm,hr⟩ := hg h
        exact ⟨_,hf.mono hwu, fun e => (hm e).mono hwu, hr⟩
      | const a =>
        exact ⟨_, .const (d.rep a), fun _ => .const _, fun _ => d.rel_rep a⟩
      | act j _ ih =>
        obtain ⟨_,hf,hm,hr⟩ := ih
        exact ⟨_, hf.act j, fun e => (hm e).act j, fun z => (hr z).act j⟩
      | mul _ _ ih ik =>
        obtain ⟨_,hf,hm,hr⟩ := ih
        obtain ⟨_,kf,km,kr⟩ := ik
        exact ⟨_, hf.mul kf, fun e => (hm e).mul (km e), fun z => (hr z).mul (kr z)⟩

      | sum j _ _ ih ik =>
        obtain ⟨_,hf,hm,hr⟩ := ih
        obtain ⟨_,kf,km,kr⟩ := ik
        exact ⟨_, hf.sum kf j, fun e => (hm e).sum j (km e), fun z => (hr z).sum (kr z) j⟩
      | shift h _ ih =>
        obtain ⟨_,hf,hm,hr⟩ := ih
        exact ⟨_, hf.shift h.regOn, fun e => (hm e).shift h, fun z => (hr z).shift _⟩
    obtain ⟨_,hf,hm,hr⟩ :=
      aux (hx'.of_shift_imp (fun h => h.mono (interior_subset.trans Set.inter_subset_left)))
    exact integrate isOpen_interior (hf.gap (d.rep y))
      (fun e => (((hon e).mono hwu).markedOn isOpen_interior).wpshOn (.var (hm e)) _)
      (fun z => (hr z).avg_gap (d.rel_rep y)) p hpw

lemma On.of_evaluated (hU : IsOpen U) (d : S.Disintegration μ L)
    (hon : ∀ e, On (L e) U (m e))
    (hg : ∀ {A} {x}, x ∈ g A →
      UniformTameOn U (fun e z => d.rep (x z) e) ∧
      ∀ e, MarkOn (L e) U (m e) (fun z => d.rep (x z) e)) :
    On S U g :=
  .of_disintegrated hU d hon fun hx =>
    ⟨_, (hg hx).1.spread, (hg hx).2, fun _ => d.rel_rep _⟩

end OAI.NumberTheory.Langlands.Jensen
