module

public import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence
public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds
import OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Supplements on the threshold definition

* Our canonical topology is **the** usual topology on a finite-dimensional
  real vector space.
* For fixed subvariety, the threshold is independent of the chosen resolution.
-/

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory AlgebraicGeometry

public theorem numericalTopology_eq (E : Type*) [AddCommGroup E] [Module ℝ E]
    [t : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] : numericalTopology E = t := by
  let f : E →ₗ[ℝ] (E →ₗ[ℝ] ℝ) → ℝ := LinearMap.pi id
  have hf : Function.Injective f := by
    intro x y h
    exact (Module.Free.chooseBasis ℝ E).eval_injective
      (LinearMap.ext (fun g => congrFun h g))
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr hf)).eq_induced.symm

/-- In particular, in finite dimension, this is also the subspace topology
from test degrees as coordinates. -/
public theorem numericalTopology_nOne (X : Scheme.{0}) [FiniteDimensional ℝ (NOne X)] :
    numericalTopology (NOne X) = (inferInstance : TopologicalSpace (NOne X)) :=
  numericalTopology_eq _

public lemma CanonicalSpec.qEff_resolves_iff_resolves (canon : CanonicalSpec)
    {k : Type} [Field k] [CharZero k] {X Y Y' : Scheme.{0}} {π : X ⟶ Sp k} [IsSeparated π]
    {D : Set X} {f : Y ⟶ X} {f' : Y' ⟶ X}
    (hf : Resolves π D f) (hf' : Resolves π D f') (n : ℕ) (H : X.Line) :
    QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / f.lineMap H) ↔
      QEff (logCanonical (f' ≫ π) (f' ⁻¹' D) ^ n / f'.lineMap H) := by
  obtain ⟨Z, b, b', hb, hb', e⟩ := hf.common hf'
  have := hf.integral
  have := hf'.integral
  have := hf.proper_comp
  have := hf'.proper_comp
  have := hf.snc.smooth
  have := hf'.snc.smooth
  rw [← canon.qEff_resolves_iff hf.snc.nc hb, ← canon.qEff_resolves_iff hf'.snc.nc hb']
  have h : b.lineMap (f.lineMap H) = b'.lineMap (f'.lineMap H) := by
    simpa only [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] using
      congrArg (fun g ↦ g.lineMap H) e
  change QEff (logCanonical _ ((b ≫ f) ⁻¹' D) ^ n / _) ↔ _
  rw [h, ← Category.assoc, e, Category.assoc]
  rfl

namespace GoodTau

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y V V' : Scheme.{0}} {π : X ⟶ Sp k} [IsSeparated π]
  {D : Set X} {H : X.Line} {t : ℝ}
  (g : GoodTau π D H t) (canon : CanonicalSpec)
  [IsIntegral Y] [Nontrivial Y] (i : Y ⟶ X) [IsClosedImmersion i]
  (hne : i ⁻¹' badUnion π D ≠ Set.univ)
  {f : V ⟶ Y} (hf : Resolves (i ≫ π) (i ⁻¹' D) f)
  {f' : V' ⟶ Y} (hf' : Resolves (i ≫ π) (i ⁻¹' D) f')

include g canon hne hf hf'

private theorem threshold_le :
    pseudoeffectiveThreshold
        (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)) ((f ≫ i).lineMap H)
    ≤ pseudoeffectiveThreshold
        (logCanonical (f' ≫ i ≫ π) (f' ⁻¹' i ⁻¹' D)) ((f' ≫ i).lineMap H) := by
  by_contra! h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  have hq0 : (0 : ℝ) < q := (g.pos.trans_le (g.bound i hne _ hf').1).trans hq
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq0.le)
  have eq : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg hn]
  rw [eq] at hq hq'
  have eff := (g.bound i hne _ hf).2.qeff _ _ q.den_pos hq'
  have := hf'.projective
  apply hq.not_ge
  apply Numerical.le_threshold (f' ≫ i ≫ π) (g.bound i hne _ hf').2 q.den_pos
  rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, ← map_pow] at eff ⊢
  exact (canon.qEff_resolves_iff_resolves hf hf' _ _).mp eff

/-- For fixed subvariety in the definition of τ, the threshold is independent
of resolution. -/
public theorem threshold_eq :
    pseudoeffectiveThreshold
        (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)) ((f ≫ i).lineMap H)
    = pseudoeffectiveThreshold
        (logCanonical (f' ≫ i ≫ π) (f' ⁻¹' i ⁻¹' D)) ((f' ≫ i).lineMap H) :=
  le_antisymm (threshold_le g canon i hne hf hf') (threshold_le g canon i hne hf' hf)

end GoodTau

namespace Numerical

variable {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp k) [IsProjective π]
include π

/-- Classes of effective bundles are exactly classes of effective Cartier
divisors. -/
public theorem eff_cartier_classes :
    (numClass '' Set.ofPred Eff : Set (NOne X)) =
      {v | ∃ I : X.IdealSheafData, I.IsCartier ∧ numClass (cartierLine I) = v} := by
  ext v
  constructor
  · rintro ⟨L, ⟨s, hs, x, hx⟩, rfl⟩
    obtain ⟨_, j, _, hc⟩ := exists_cut_of_ne hs (fun e => hx.ne_zero (congrFun e x))
    have h := hc.toCuts.isCartier
      (fun y => isRegular_iff_mem_nonZeroDivisors.mp (hc.regular y))
    exact ⟨_, h, numClass_congr π ((cuts_cartier h).isomorphic hc.toCuts h)⟩
  · rintro ⟨I, h, rfl⟩
    have hc := cuts_cartier h
    have hn := (isRegular_iff_mem_nonZeroDivisors.mpr
      (hc.regular h Classical.ofNonempty)).ne_zero
    exact ⟨_, ⟨_, hc.reg, _, gen_unit_of_ne hc.reg (fun e => hn (congrFun e _))⟩, rfl⟩

end Numerical
end OAI.NumberTheory.Vojta.Geometry
