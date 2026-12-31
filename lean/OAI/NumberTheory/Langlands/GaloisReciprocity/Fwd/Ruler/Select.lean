module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Budget
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Layer selector

Find a flat ultraselector (or sequence in the countable case) satisfying
infinitely many budget constraints. We use separation and a Pták-type principle.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Ruler

section

open MeasureTheory RealRMK CompactlySupported

private theorem ptak {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : ℕ → C(K,ℝ)) (hb : ∀ n x, ‖f n x‖ ≤ 1)
    {S : Set C(K,ℝ)} (hs : Convex ℝ S) (hf : ∀ n, f n ∈ S)
    {a : ℝ} (ha : 0 < a) (h : ∀ g ∈ S, ∃ x, a ≤ g x) :
    ∃ x, ∃ᶠ n in atTop, f n x ≠ 0 := by
  let D := {g : C(K,ℝ) | MapsTo g univ (Iio a)}
  have ho : IsOpen D := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Iio
  have hc : Convex ℝ D := fun _ hu _ hv _ _ hx hy hxy _ hz =>
    convex_Iio a (hu hz) (hv hz) hx hy hxy
  have hd : Disjoint D S := by
    apply disjoint_left.mpr
    intro g hg hg'
    obtain ⟨x,hx⟩ := h g hg'
    exact hx.not_gt (hg (mem_univ x))
  obtain ⟨F,u,hi,lo⟩ := geometric_hahn_banach_open hc ho hs hd
  have up : 0 < u := by simpa using hi 0 (fun _ _ => ha)
  have mono : Monotone F := by
    intro g g' hgg
    by_contra! ht
    let b := u / (F g - F g')
    have nn : 0 ≤ b := div_nonneg up.le (sub_pos.mpr ht).le
    have hD : b • (g-g') ∈ D := fun x _ =>
      lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr (hgg x))) ha
    have := hi _ hD
    rw [map_smul, map_sub, smul_eq_mul, show b * _ = u from
      div_mul_cancel₀ _ (sub_pos.mpr ht).ne'] at this
    exact lt_irrefl _ this
  borelize K
  let Λ : (K →C_c ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun g => F g.toContinuousMap
    map_add' := fun _ _ => map_add F _ _
    map_smul' := fun _ _ => map_smul F _ _
    monotone' := fun _ _ hgg => mono hgg
  }
  have bound (n) : u ≤ ∫ x, f n x ∂rieszMeasure Λ := by
    let g : K →C_c ℝ := ⟨f n, HasCompactSupport.of_compactSpace _⟩
    exact (lo _ (hf n)).trans (integral_rieszMeasure Λ g).ge
  by_contra! hz
  refine up.not_ge (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds ?_ bound)
  rw [show (0:ℝ) = ∫ _x : K, (0:ℝ) ∂rieszMeasure Λ from (integral_zero ..).symm]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (f n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (hb n))
    (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  exact (hz x).mono fun _ => Eq.symm

end

variable {A : Type*} [PartialOrder A] [BoundedOrder A] (r : Ruler A)

/-- Every test flat along u. -/
def FlatLimit (u : Ultrafilter (Layer A)) : Prop :=
  ∀ f, r.Test f → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in (u : Filter (Layer A)), r.Flat f ε L

private theorem closed_flatLimit : IsClosed {u | r.FlatLimit u} := by
  simp only [FlatLimit, ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_iInter fun ε => isClosed_iInter fun he =>
      ultrafilter_isClosed_basic {L | r.Flat f ε L}

variable {r} {g : Layer A → ℝ} {b b' : ℝ}

theorem Budget.exists_flatLimit (h : r.Budget g b) (hn : ∀ L, 0 ≤ g L) (hb : b < b') :
    ∃ u, r.FlatLimit u ∧ ∀ᶠ L in (u : Filter (Layer A)), g L < b' := by
  classical
  let D := Finset {f // r.Test f} × ℕ
  have req (d : D) : ∃ L, g L < b' ∧
      ∀ f ∈ d.1.image Subtype.val, r.Flat f (1/(d.2 + 1 : ℝ)) L := by
    apply h.flatten hn hb _ (by positivity)
    intro f hf
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf
    exact f.property
  choose L hl hk using req
  let v : Ultrafilter D := .of atTop
  refine ⟨v.map L, ?_, ?_⟩
  · intro f hf ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    change ∀ᶠ d in (v : Filter D), r.Flat f ε (L d)
    apply Ultrafilter.of_le
    filter_upwards [eventually_ge_atTop (({⟨f,hf⟩},n) : D)] with d hd
    have hm : f ∈ d.1.image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨f,hf⟩,hd.1 (Finset.mem_singleton_self _),rfl⟩
    apply (hk d f hm).mono
    refine le_trans ?_ hn.le
    gcongr; exact hd.2
  · exact (show ∀ᶠ d in (v : Filter D), g (L d) < b' from .of_forall hl)

open scoped Classical

omit [BoundedOrder A] in
private theorem continuous_hit (p : Layer A → Prop) :
    Continuous (fun u : Ultrafilter (Layer A) =>
      if {L | p L} ∈ u then (1 : ℝ) else 0) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  simp only [ContinuousAt]
  split_ifs with hu
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ultrafilter_isOpen_basic _).mem_nhds hu] with x hx
    exact (ite_eq_left hx).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ultrafilter_isClosed_basic _).isOpen_compl.mem_nhds hu] with x hx
    exact (ite_eq_right hx).symm

/-- Success along a common flat ultralimit, for infinitely many requests. -/
theorem select {p : ℕ → Layer A → Prop}
    (h : ∀ n, r.Most (p n) b) (hb : b < 1) :
    ∃ u, r.FlatLimit u ∧
      ∃ᶠ n in atTop, ∀ᶠ L in (u : Filter (Layer A)), p n L := by
  let K := {u // r.FlatLimit u}
  have : CompactSpace K := isCompact_iff_compactSpace.mp r.closed_flatLimit.isCompact
  let f (n : ℕ) : C(K,ℝ) := ⟨fun u => if {L | p n L} ∈ u.val then 1 else 0,
    (continuous_hit (p n)).comp continuous_subtype_val⟩
  have fn (n) (u : K) : ‖f n u‖ ≤ 1 := by
    dsimp only [f, ContinuousMap.coe_mk]
    split <;> simp
  -- A convex invariant on continuous functions of flat ultralimits:
  -- the complement has an actual nonnegative layer representative with
  -- the original budget.
  let S : Set C(K,ℝ) := {F | ∃ g, r.Budget g b ∧ (∀ L, 0 ≤ g L) ∧
    ∀ u : K, ∀ᶠ L in (u.val : Filter (Layer A)), g L = 1 - F u}
  have hs : Convex ℝ S := by
    rintro F ⟨g,hg,gn,gu⟩ F' ⟨j,hj,jn,ju⟩ a a' ha ha' e
    have t := (hg.mul ha).add (hj.mul ha')
    rw [← add_mul, e, one_mul] at t
    refine ⟨_,t,fun L => add_nonneg (mul_nonneg ha (gn L)) (mul_nonneg ha' (jn L)),
      fun u => ?_⟩
    filter_upwards [gu u,ju u] with L ge je
    rw [ge,je,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    linarith
  have hf (n) : f n ∈ S := by
    refine ⟨_,h n,fun L => by split <;> simp,fun u => ?_⟩
    dsimp only [f, ContinuousMap.coe_mk]
    split_ifs with hu
    · filter_upwards [hu] with L hL
      rw [ite_eq_left hL, sub_self]
    · filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hu] with L hL
      change ¬ p n L at hL
      rw [ite_eq_right hL, sub_zero]
  obtain ⟨c,hc,cp⟩ := exists_between hb
  have hit : ∀ F ∈ S, ∃ u, 1-c ≤ F u := by
    rintro F ⟨g,hg,gn,gu⟩
    obtain ⟨u,hu,low⟩ := hg.exists_flatLimit gn hc
    obtain ⟨L,l,e⟩ := (low.and (gu ⟨u,hu⟩)).exists
    exact ⟨⟨u,hu⟩, by linarith⟩
  obtain ⟨u,hu⟩ := ptak f fn hs hf (sub_pos.mpr cp) hit
  refine ⟨u.val,u.property,hu.mono fun n hn => ?_⟩
  dsimp only [f, ContinuousMap.coe_mk] at hn
  split at hn
  · assumption
  · contradiction

end Ruler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
