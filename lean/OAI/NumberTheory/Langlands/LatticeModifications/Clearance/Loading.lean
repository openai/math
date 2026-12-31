module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Loading a compact palette

Uniform quantitative basis witnesses for compact families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Filter Topology

private lemma localLift {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : X → E →ₗ[ℝ] F) (hc : ∀ y, Continuous (f · y))
    {x : X} (hs : Function.Surjective (f x)) (z : F) :
    ∃ v : X → E, ContinuousAt v x ∧ ∀ᶠ y in 𝓝 x, f y (v y) = z := by
  have := FiniteDimensional.complete ℝ F
  obtain ⟨g,hg⟩ := (f x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  let L := fun y => ((f y).comp g).toContinuousLinearMap
  have cL := continuous_clm_apply (f := L) |>.mpr fun u => hc (g u)
  have Lx : L x = 1 := ContinuousLinearMap.ext fun u => DFunLike.congr_fun hg u
  have U := show IsUnit (L x) from Lx ▸ isUnit_one
  have k : ContinuousAt (fun y => Ring.inverse (L y)) x :=
    (show ContinuousAt Ring.inverse (L x) from NormedRing.inverse_continuousAt U.unit).comp cL.continuousAt
  refine ⟨fun y => g ((Ring.inverse (L y)) z), ?_, ?_⟩
  · exact g.continuous_of_finiteDimensional.continuousAt.comp
      (continuousAt_clm_apply.mp k z)
  · filter_upwards [cL.continuousAt.eventually (Units.isOpen.mem_nhds U)] with y hy
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hy) z

variable {Leg : Type} (c : ClockData Leg)
  {I : Type*} [Fintype I] {h : I → ℚ}

theorem eventually_load [Fintype Leg] (hh : ∀ i, 0 < h i) {z : I → c.Color}
    (hz : Function.Surjective (c.span.comp (c.polar z))) :
    ∀ᶠ x : ℝ × (I → c.Color) in 𝓝 (0,z), Load c x.1 x.2 h := by
  classical
  let X := ℝ × (I → c.Color)
  let p : X := (0,z)
  have hp (i : I) : (0 : ℝ) < h i := by exact_mod_cast hh i
  have base : ∀ᶠ x : X in 𝓝 p, ∀ i, x.1 ≤ h i := by
    exact eventually_all.mpr fun i => (continuous_fst.tendsto p).eventually
      (ge_mem_nhds (hp i))
  have total : ∀ᶠ x : X in 𝓝 p, x.1 * ∑ i, (h i : ℝ) ≤ 1 := by
    exact ((continuous_fst.mul continuous_const).tendsto p).eventually
      (ge_mem_nhds (by simp [p]))
  let f := fun x : X => c.span.comp (c.polar x.2)
  have lifts : ∀ᶠ x in 𝓝 p, ∀ j, ∃ u, f x u = Pi.single j 1 ∧ ∀ i, x.1 * |u i| ≤ h i := by
    refine eventually_all.mpr fun j => ?_
    have hc (u : I → ℝ) : Continuous (f · u) :=
      c.span.continuous_of_finiteDimensional.comp
        (c.continuous_polar continuous_snd continuous_const)
    obtain ⟨v,hv,h'⟩ := localLift f hc (x := p) hz (Pi.single j 1)
    have b : ∀ᶠ x in 𝓝 p, ∀ i, x.1 * |v x i| ≤ h i := by
      refine eventually_all.mpr fun i => ?_
      exact (continuous_fst.continuousAt.mul
        ((continuous_apply i).continuousAt.comp hv).abs).eventually
          (ge_mem_nhds (by simpa [p] using hp i))
    filter_upwards [h',b] with x hx bx
    exact ⟨_,hx,bx⟩
  filter_upwards [base,total,lifts] with x hb ht hl
  refine ⟨hb,ht,fun j => ?_⟩
  obtain ⟨u,hu,b⟩ := hl j
  refine ⟨u, ?_, ?_, b⟩
  · change f x u j = 1
    rw [hu,Pi.single_eq_same]
  · intro k hk
    change f x u k = 0
    rw [hu,Pi.single_eq_of_ne hk]

theorem eventually_load_uniform [Fintype Leg] (hh : ∀ i, 0 < h i)
    {K : Set (I → c.Color)} (hc : IsCompact K)
    (hK : ∀ z ∈ K, Function.Surjective (c.span.comp (c.polar z))) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ z ∈ K, Load c σ z h :=
  hc.eventually_forall_of_forall_eventually fun z hz => eventually_load c hh (hK z hz)

theorem span_surjective : Function.Surjective (c.span (R := ℝ)) := by
  intro v
  let e : c.Jump → ℝ
    | ⟨.inl i,_⟩ => v (.inl i)/2
    | ⟨.inr i,j⟩ => if j.val = 0 then 0 else v (.inr i)
  refine ⟨e, funext fun i => ?_⟩
  cases i with
  | inl i =>
    change v (.inl i)/2 + v (.inl i)/2 = v (.inl i)
    exact add_halves _
  | inr i =>
    change v (.inr i) - 0 = v (.inr i)
    exact sub_zero _

theorem span_polar_surjective {z : I → c.Color}
    (hz : Function.Surjective (c.polar z)) :
    Function.Surjective (c.span.comp (c.polar z)) :=
  (span_surjective c).comp hz

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
