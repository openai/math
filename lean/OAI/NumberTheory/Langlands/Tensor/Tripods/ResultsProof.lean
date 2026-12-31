module

public import OAI.NumberTheory.Langlands.Tensor.Tripods.ResultsDefs
import OAI.NumberTheory.Langlands.Tensor.Tripods.Tree
import OAI.NumberTheory.Langlands.Tensor.Products
import OAI.NumberTheory.Langlands.Mean.Measure

/-! Shape and finite-place budgets. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Tripods

open CategoryTheory.Langlands

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem isometry_shift (u : E) : Isometry (shift (ι := ι) u) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Canopy.dist_sq, Canopy.dist_sq]
  simp [shift]

omit [InnerProductSpace ℝ E] in
private theorem paths (x : Sites E ι) (a b : E) :
    dist (shift a x) (shift b x) = dist a b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Canopy.dist_sq]
  simp [shift]

private theorem scale (s : ℝ) (hs : 0 < s) (x y : Sites E ι) :
    dist (s • x) (s • y) = s * dist x y := by
  obtain ⟨_,_,⟨x,rfl⟩,y,rfl⟩ := Canopy.exists_apartment x y
  rw [← Canopy.apartment_smul _ _ hs.le, ← Canopy.apartment_smul _ _ hs.le,
    Canopy.dist_apartment, Canopy.dist_apartment, dist_smul₀, Real.norm_of_nonneg hs.le]

variable [PlacementAPI]

private theorem invariant {K} [Field K] {p : Price (Sites E ι) K} {τ}
    (law : p.MetricLaw τ) (na : τ.side = 0) (u : E) :
    p.along (shift u) = p := by
  refine Price.ext (fun A t => ?_)
  have act a := law.along (isometry_shift a)
  by_cases ht : t = 0
  · exact ((act u).bot_iff.mpr ht).trans (law.bot_iff.mpr ht).symm
  let f (a : E) := ((p.along (shift a)).eval A t).unbotD 0
  have eq (a) : (p.along (shift a)).eval A t = ↑(f a) :=
    (coe_unbotD ((act a).bot_iff.not.mpr ht) _).symm
  have bound : BddAbove (Set.range f) := by
    apply ((Price.isCompact_metricLaw _ τ).image_of_continuousOn
      (Price.continuousOn_eval_real A t (fun _ h => Price.MetricLaw.toLaw h |>.toWeakLaw))).bddAbove.mono
    exact Set.range_subset_iff.mpr (fun a => ⟨_, act a, rfl⟩)
  have flat a : f a = ⨆ x, f x := by
    have k : (⨆ x, f x) ≤ (1/2)*f a + (1/2)*(⨆ x, f x) := by
      refine ciSup_le fun b => ?_
      let c := b+b-a
      have ab : dist a b = (1/2) * dist a c := by
        rw [dist_eq_norm, dist_eq_norm, show a-c = (2:ℝ) • (a-b) from by
          rw [two_smul]; unfold c; abel]
        rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
        ring
      have bc : dist b c = dist a b := by
        rw [dist_eq_norm, dist_eq_norm, show b-c = a-b from by unfold c; abel]
      have h := law.jointConvex na A t (shift a) (shift c) (shift b)
        (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
        (fun _ => by rw [paths,paths,ab]) (fun _ => by rw [paths,paths,bc,ab])
      simp only [← Price.along_eval, eq, ← WithBot.coe_mul, ← WithBot.coe_add,
        WithBot.coe_le_coe] at h
      linarith [le_ciSup bound c]
    exact le_antisymm (le_ciSup bound a) (by linarith)
  have z : shift (ι := ι) (0:E) = id := by ext <;> simp [shift]
  rw [eq, flat u, ← flat 0, ← eq, z, Price.along_id]

variable [WidthAPI]

private theorem shape {K} [Field K] {p : Price (Sites E ι) K} {τ}
    (law : p.MetricLaw τ) (na : τ.side = 0) : Shape p τ :=
  ⟨law.gaussianLaw na,law.jointConvex na,invariant law na,sumRule law na⟩

private theorem geometry {K} [Field K] {p : Price (Sites E ι) K}
    (law : p.MetricLaw .trivial) (hom : p.Homogeneous) : Geometry p := by
  refine ⟨shape law rfl,hom, ?_⟩
  intro κ _ e l
  have h := law.along (Canopy.isometry_apartment e l)
  refine ⟨h.gaussianLaw rfl, ?_, h.euclideanMotion rfl⟩
  intro s hs
  rw [Price.along_along, ← Price.scale_along, ← hom s hs, Price.along_along]
  exact congrArg p.along (funext (Canopy.apartment_smul e l hs.le))

variable [ReductionAPI]

private theorem localShape {K} [NormedField K] [IsUltrametricDist K]
    {q : Price (Sites E ι) K} {τ} (law : q.MetricLaw τ)
    (na : τ.side = 0) (he : ∀ x, τ.abs x = ‖x‖) : LocalShape q τ := by
  refine ⟨shape law na, ?_⟩
  intro κ _ e l
  have h := law.along (Canopy.isometry_apartment e l)
  exact ⟨h.gaussianLaw na, h.reduces na he⟩

theorem of_canopy (h : CanopyAdelic) : Target := by
  intro E _ _ _ ι A _ _ _
  obtain ⟨H,hh⟩ := h E ι A
  refine ⟨H,geometry hh.toMetricLaw hh.homogeneous,?_⟩
  intro K _ _ j V
  obtain ⟨μ,laws⟩ := hh.laws j (fun v : FinPlace K => v.toPlace)
    (fun _ _ => Place.finite.inj) (fun _ => trivial)
    (fun v => (V v).f) (fun v => (V v).tariff) (fun v => (V v).realizes)
  have law := hh.toMetricLaw.over (Tariff.compatible_trivial j)
  have hom := hh.homogeneous.over j
  have loc v : AdelicComparison.Local (H.over j) (V v) (μ v) :=
    (laws.localLaw v).local_draw law hom scale
  refine ⟨μ,loc,?_,?_,fun v => Mean.exists_integral_subtype _ (loc v).mass⟩
  · intro v q hq
    have na := (V v).finite_side
    exact ⟨localShape ((loc v).unit q hq).toMetricLaw na (V v).abs,
      fun r hr => localShape ((loc v).scaled q hq r hr).toMetricLaw
        (by rw [Tariff.times_side,na,mul_zero]) (by rw [Tariff.times_abs]; exact (V v).abs)⟩
  · intro r hr α _ F t ht s hs
    exact laws.finite_product hom (fun v => (V v).realizes.1) (fun v => (V v).scale)
      hr F ht hs

end OAI.NumberTheory.Langlands.Tensor.Tripods
