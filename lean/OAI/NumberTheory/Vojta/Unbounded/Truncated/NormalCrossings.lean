module

public import OAI.NumberTheory.Vojta.Unbounded.Truncated.OpenBound
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ClosedPointEstimate
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ClosedPointEstimate
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean

/-!
# SNC to NC
-/

public section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge hiding Bound bound_of_atlas bound_snc push_bound bound_nc

namespace OAI.NumberTheory.Vojta.Unbounded.Truncated

variable {k : Type} [Field k] [NumberField k]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  {π : X ⟶ Sp k} [IsProper π] {D : Set X}

theorem bound_snc (S : HeightSpec) (C : CountSpec) (gen : ChartGeneratorThm) (jt : RelativeJacobianBound)
    (snc : SNC π D) (M : ReductionModel π)
    {A : X.Line} (b : Geometry.Big A) {hK hA : X → ℝ}
    (wK : IsWeil (logCanonical π D) hK) (wA : IsWeil A hA)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hK hA r ε := by
  have := snc.smooth
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ k X.Fn
  have := isNoetherian_of_finiteType π
  obtain ⟨n, d, s, hn, hs, det⟩ := gen snc

  have : Nonempty (Atlas (logCanonical π D) D) := by
    apply atlas_of_relative n d s hs
    intro c
    obtain ⟨z, hz⟩ := snc.exists_logChart c (hn c)
    obtain ⟨u, hu, he⟩ := det c z hz
    exact ⟨X.toFn c ∘ z, u, hz.toFn_ne_zero, hu, he,
      fun hc i => exists_raw_unit (hz.isUnit_off snc.isClosed hc i)⟩
  have hg := generic_avoid snc.isClosed (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  exact bound_of_atlas S C jt M snc.isClosed hg this.some b wK wA r hε

private lemma push_bound (S : HeightSpec) (C : CountSpec)
    (nc : NC π D) (M : ReductionModel π)
    {f : Y ⟶ X} [IsProper (f ≫ π)] (bir : Geometry.Birat f) (N : ReductionModel (f ≫ π))
    {L : X.Line} {L' : Y.Line} {s : Y.Raw}
    (hs : (L' / f.lineMap L).Reg s) (hu : ∀ z, f z ∈ isoLocus f → IsUnit (s z))
    {hK hA : X → ℝ} {g : Y → ℝ} (wK : IsWeil L hK) (wg : IsWeil L' g)
    {r : ℕ} {ε : ℝ} (h : Bound N (f ⁻¹' D) g (fun z => hA (f z)) r ε) :
    Bound M D hK hA r ε := by
  have := IsProper.of_comp f π
  obtain ⟨U, hU, -, good⟩ := h
  obtain ⟨V, hV, iso, sub⟩ :=
    bir.exists_dense_open_preimage_subset (U.isOpen.dense ⟨_, hU⟩)
  obtain ⟨q, lo⟩ := S.lower (f ≫ π) (S.div wg (S.pull wK f)) hs
  obtain ⟨t, cnt⟩ := C.pull M N f nc.isClosed

  obtain ⟨z, hz⟩ := hV.nonempty
  refine ⟨V ⊓ ⟨Dᶜ, nc.isClosed.isOpen_compl⟩,
    ⟨(genericPoint_specializes z).mem_open V.isOpen hz,
      generic_avoid nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)⟩,
    fun _ hz => hz.2, ?_⟩
  intro u hu'
  obtain ⟨c, hi⟩ := good u hu'
  refine ⟨c + |t - q|, ?_⟩
  intro F _ _ E _ _ _ x hx hd
  obtain ⟨y, rfl⟩ := lift_pt x (iso hx.1)
  rw [Scheme.pt.support_pt] at hx ⊢
  refine (combine (lo y (hu _ (iso hx.1))) (hi F y (sub hx.1) hd)
    (cnt y hx.2)).trans (add_le_add_right ?_ _)
  rw [add_sub_assoc]
  exact add_le_mul (one_le_cost _ hu'.le) _ _

theorem bound_nc (S : HeightSpec) (C : CountSpec) (can : CanonicalSpec)
    (gen : ChartGeneratorThm) (jt : RelativeJacobianBound) [Smooth π]
    (nc : NC π D) (M : ReductionModel π)
    {A : X.Line} (b : Geometry.Big A) {hK hA : X → ℝ}
    (wK : IsWeil (logCanonical π D) hK) (wA : IsWeil A hA)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hK hA r ε := by
  have := isNoetherian_of_finiteType π
  obtain ⟨Y, f, _, _, bir, snc⟩ :=
    exists_resolves π nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have := snc.smooth
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  obtain ⟨s, hs, hu⟩ := can.discrepancy f nc snc (constRdim _) (constRdim _)
  obtain ⟨g, wg⟩ := S.exists_height (f ≫ π) (logCanonical (f ≫ π) (f ⁻¹' D))
  obtain ⟨N⟩ := C.exists_model (f ≫ π)
  exact push_bound S C nc M bir N hs (fun z hz => hu z (etaleAt hz)) wK wg
    (bound_snc S C gen jt snc N (b.pull_birat bir) wg (S.pull wA f) r hε)

end OAI.NumberTheory.Vojta.Unbounded.Truncated
