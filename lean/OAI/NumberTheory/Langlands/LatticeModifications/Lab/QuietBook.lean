module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookEuler
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Euler.Chain

/-!
# Quiet directions in books

The polarization matrices can also vary; pass kernel statements
at full rank by continuity of a right inverse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open Euler _root_.Filter Topology

variable {I : Type}

section Linear
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ F] {l : Filter I}

private theorem tends_one (m : I → F →L[ℝ] F)
    (h : ∀ x, Tendsto (fun i => m i x) l (𝓝 x)) :
    Tendsto m l (𝓝 1) := by
  let f : (F →L[ℝ] F) →ₗ[ℝ] (F → F) :=
    ⟨⟨fun g => g,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have e := LinearMap.isClosedEmbedding_of_injective (f := f)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  exact e.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kernel continuity at a pointwise limit, provided the latter map is surjective. -/
theorem exists_approx_kernel {p : E →ₗ[ℝ] F} (hp : Function.Surjective p)
    {f : I → E →ₗ[ℝ] F} (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (p x)))
    {x} (hx : p x = 0) :
    ∃ u, Tendsto u l (𝓝 x) ∧ ∀ᶠ i in l, f i (u i) = 0 := by
  let := FiniteDimensional.complete ℝ F
  obtain ⟨r,hr⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let m i := ((f i).comp r).toContinuousLinearMap
  have tm : Tendsto m l (𝓝 1) := by
    refine tends_one _ fun y => ?_
    change Tendsto (fun i => f i (r y)) _ (𝓝 y)
    simpa only [show p (r y) = y from DFunLike.congr_fun hr y] using h (r y)
  let : ContinuousEval (F →L[ℝ] F) F F :=
    ⟨continuous_fst.clm_apply continuous_snd⟩
  have ti := ((NormedRing.inverse_continuousAt 1).tendsto.comp tm).eval (h x)
  refine ⟨fun i => x - r (Ring.inverse (m i) (f i x)), ?_, ?_⟩
  · simpa [hx] using tendsto_const_nhds (x := x) |>.sub
      ((r.continuous_of_finiteDimensional.tendsto _).comp ti)
  · filter_upwards [tm (Units.isOpen.mem_nhds isUnit_one)] with i hi
    rw [map_sub]
    change f i x - (m i * Ring.inverse (m i)) (f i x) = 0
    rw [Ring.mul_inverse_cancel _ hi]
    exact sub_self _

end Linear

namespace Catalog.InPrint

variable {ι : Type} [Finite ι] {L : Lab ι} {U : UFrame I}
variable {d} {B : Catalog U L} {P : Press B.C}
variable [BookLaw]

open scoped CoeffNorm in
theorem quiet (b : B.InPrint d P) {v : ι → ℂ} {u : I → ι → ℂ}
    (t : Tendsto u U.f (𝓝 v))
    (h : ∀ᶠ i in U.f, ∀ [Finite (B.idx i)],
      (B.A i).P.Quiet ((B.path i).lin (u i))) :
    (B.print P).P.Quiet v := by
  intro X
  obtain ⟨Y,⟨e⟩⟩ := b.valid.exists_rep X
  rw [← b.bench.χ_iso e]
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_diff (.of_forall fun i => totalDegree_dir_le _)
      ((continuous_dir.tendsto _).comp t)
      (b.stock.lot.mono fun _ a => a.piece_degree _)
      (b.χ Y)) tendsto_const_nhds ?_
  filter_upwards [b.stock.lot,h] with i hi h
  let := hi.finite
  rw [piece,map_smul,Route.pull,diff_pull,pushDir_dir,h,map_zero,smul_zero]

theorem silent (b : B.InPrint d P) {v : ι → ℝ} {u : I → ι → ℝ}
    (t : Tendsto u U.f (𝓝 v))
    (h : ∀ᶠ i in U.f, ∀ [Finite (B.idx i)],
      (B.A i).P.Silent ((B.path i).vec (u i))) :
    (B.print P).P.Silent v :=
  b.quiet ((continuous_rc.tendsto _).comp t) (by
    simpa only [Function.comp_apply,Route.real] using h)

variable {ν : Type} [Finite ν] {p : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)}

theorem nominal (b : B.InPrint d P) (hp : Function.Surjective p)
    {f : I → (ι → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (t : ∀ x, Tendsto (fun i => f i x) U.f (𝓝 (p x)))
    (h : ∀ᶠ i in U.f, ∀ [Finite (B.idx i)] x, f i x = 0 →
      (B.A i).P.Silent ((B.path i).vec x)) :
    (B.print P).P.Nominal p := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ν
  intro x hx
  obtain ⟨u,tu,hu⟩ := exists_approx_kernel hp t hx
  refine b.silent tu ?_
  filter_upwards [h,hu] with i hi e _ using hi _ e

end Catalog.InPrint
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
