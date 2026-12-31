module

public import OAI.NumberTheory.Langlands.Jensen.Stile
public import OAI.NumberTheory.Langlands.RayDefs
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.BLine.LineBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Thermal motion in a closed stile

In particular temperature translation along a fixed Euclidean direction,
even with variable harmonic time. No additional harmonicity test needed
when moving on the parallel locus: the two Busemann functions are already
subharmonic and sum to zero. -/

public section

namespace OAI.NumberTheory.Langlands.Jensen
open BLine Rack Set _root_.Filter

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
    {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
    {D U : Set (BLine K)} {x : K → S A} {f : ℝ → S A}
    [IsAlgClosed K] [CompleteSpace K]
    [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]

namespace MarkOn
variable {g : Gens S K}

lemma parallel_harmonic (hx : MarkOn S U g x) (o : IsOpen U) (j : On S U g)
    (p : ∀ z, pt z ∈ U → GeoParallel f (x z)) :
    HarmOn U (fun z => (titsEnd f).busemann (f 0) (x z)) := by
  refine (hx.busemann_const _ _ o j).harmOn
    ((hx.busemann_const (titsBack f) (f 0) o j).congr ?_)
  intro a ha
  filter_upwards [tendsto_pt_cn a (o.mem_nhds ha)] with z hz
  exact eq_neg_of_add_eq_zero_right (p z hz)

variable [MarkGeoAPI.{u,v}]

lemma parallel_slide_const (hx : MarkOn S U g x) (o : IsOpen U) (j : On S U g)
    (p : ∀ z, pt z ∈ U → GeoParallel f (x z)) (t : ℝ) :
    MarkOn S U g (fun z => slide f (x z) t) := by
  rcases le_total 0 t with h|h
  · simp only [slide_nonneg _ _ h]
    exact hx.ray_const _ _ (hx.parallel_harmonic o j p) t
  · have a := hx.parallel_harmonic o j (fun z m => (p z m).rev)
    simp only [titsEnd_rev, neg_zero] at a
    refine (hx.ray_const _ _ a (-t)).congr o (fun z _ => ?_)
    rw [← slide_neg f _ (neg_nonneg.mpr h), neg_neg]

private lemma parallel_slide_bdd (hx : MarkOn S U g x) (o : IsOpen U) (j : On S U g)
    (hf : IsGeoLine f) (p : ∀ z, pt z ∈ U → GeoParallel f (x z))
    {t} (ht : HarmOn U t) {M : ℝ} (hM : 0 < M) (b : ∀ z, pt z ∈ U → |t z| ≤ M) :
    MarkOn S U g (fun z => slide f (x z) (t z)) := by
  let r (z) := (2*M)⁻¹ * (t z + M)
  have pos : 0 < 2*M := by positivity
  have b' (z) (m : pt z ∈ U) : r z ∈ Icc 0 1 := by
    have h := abs_le.mp (b z m)
    refine ⟨mul_nonneg (by positivity) (by linarith), (inv_mul_le_iff₀ pos).mpr ?_⟩
    linarith
  have a : HarmOn U r := (ht.add (harmOn_const M)).const_mul _
  refine ((hx.parallel_slide_const o j p (-M)).interp (hx.parallel_slide_const o j p M)
    a b' ?_).congr o ?_
  · refine (harmOn_const ((|-M-M| * dist (f 1) (f 0))^2)).congr ?_
    intro q hq
    filter_upwards [tendsto_pt_cn q (o.mem_nhds hq)] with z m
    rw [hf.dist_slide_slide (p z m)]
  · intro z m
    rw [hf.interp_slide (p z m) (p z m) _ _ (b' z m).1 (b' z m).2, interp_self]
    congr 1
    dsimp [r]
    field_simp
    ring

end MarkOn

namespace Stile.Closed

variable [MarkGeoAPI.{u,v}]
    {g : Set (BLine K) → Gens S K}

theorem slide_mem (h : Closed D g) (o : IsOpen U) (s : U ⊆ D) (hx : x ∈ g U A)
    (hf : IsGeoLine f) (p : ∀ z, pt z ∈ U → GeoParallel f (x z))
    {t} (ht : HarmOn U t) : (fun z => slide f (x z) (t z)) ∈ g U A := by
  refine h.localMem o s fun q hq => ?_
  obtain ⟨M,V,nh,b⟩ := ht.regOn.bounded q hq
  obtain ⟨W,w,ow,m⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hq) nh)
  have wu := w.trans inter_subset_left
  have a := h.onOpen ow (wu.trans s)
  refine ⟨W,m,ow,wu, (a.markOn (h.anti o s ow wu A hx)).parallel_slide_bdd ow a hf
    (fun z hz => p z (wu hz)) (ht.mono wu) (lt_max_of_lt_right (b := M) zero_lt_one) ?_⟩
  intro z hz
  have e : dist (t z) 0 ≤ M := b (w hz).2
  simpa using e.trans (le_max_left M 1)

theorem image_slide_mem (h : Closed D g) (o : IsOpen U) (s : U ⊆ D)
    {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] {F : X → S A} (i : Isometry F)
    {y : K → X} (hy : (fun z => F (y z)) ∈ g U A)
    {ℓ : ℝ → X} (hl : IsGeoLine ℓ) (p : ∀ z, pt z ∈ U → GeoParallel ℓ (y z))
    {t} (ht : HarmOn U t) :
    (fun z => F (slide ℓ (y z) (t z))) ∈ g U A := by
  have k := h.slide_mem o s hy (hl.isometry i)
    (fun z hz => (geoParallel_isometry hl i _).mpr (p z hz)) ht
  simpa only [slide_isometry hl i] using k

end Stile.Closed
end OAI.NumberTheory.Langlands.Jensen
