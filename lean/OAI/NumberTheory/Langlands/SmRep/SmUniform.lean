module

public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.SmRep.Defs
import OAI.RepresentationTheory.Langlands.CartanCone.ConeDensity
import OAI.NumberTheory.Langlands.MGL.ConeMGL

/-!
# Uniform admissibility for smooth irreducible representations of GL

We apply a Cartan-cone method. For a small compact open subgroup, take a tuple
of linearly independent fixed vectors. Density gives a lower bound on dimension
of its Hecke orbit at degree 2n in terms of the dimensions at degree n from
individual entries. By Cartan decomposition the Hecke algebra is spanned by
finitely many two-sided translates of a finitely generated commuting semigroup,
so a tangent/leading-monomial argument (`Tangent`) gives a matching upper bound
up to a group-dependent constant. Comparing gives a uniform bound on tuple length.

Also covers a product of two general linear groups.
-/

public section

namespace OAI.NumberTheory.Langlands.SmRep

open RepresentationTheory.Langlands

open MGL

private lemma cone_bound {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] {J L : Subgroup G} {ι : Type} [Fintype ι]
    (c : CartanCone J ι) (hle : J ≤ L) :
    ∃ N : ℕ, ∀ π : SmRep G, π.Irred →
      FiniteDimensional ℂ (π.fixed L) ∧ Module.finrank ℂ (π.fixed L) ≤ N := by
  obtain ⟨N, hN⟩ := c.uniform
  refine ⟨N, fun π hπ => ?_⟩
  obtain ⟨hfd, h⟩ := hN π hπ
  have hs : π.fixed L ≤ π.fixed J := π.fixed_anti hle
  exact ⟨Submodule.finiteDimensional_of_le hs, (Submodule.finrank_mono hs).trans h⟩

variable {n m : ℕ} {K F : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K] [NontriviallyNormedField F] [LocalFld F] [IsUltrametricDist F]

/-- Uniform admissibility for GL over a nonarchimedean local field. -/
theorem uniform_mgl (J : Subgroup (MGL n K)) (hJ : IsOpen (J : Set (MGL n K))) :
    ∃ N : ℕ, ∀ π : SmRep (MGL n K), π.Irred →
      FiniteDimensional ℂ (π.fixed J) ∧ Module.finrank ℂ (π.fixed J) ≤ N := by
  obtain ⟨a, ha, h⟩ := exists_congrK_subset (hJ.mem_nhds J.one_mem)
  obtain ⟨_, _, ⟨c⟩⟩ := exists_cartanCone n K ha
  exact cone_bound c h

theorem Irred.admissible_mgl {π : SmRep (MGL n K)} (hπ : π.Irred) :
    π.Admissible :=
  fun J hJ => ((uniform_mgl J hJ).choose_spec π hπ).1

theorem uniform_prod_mgl (J : Subgroup (MGL n K × MGL m F))
    (hJ : IsOpen (J : Set (MGL n K × MGL m F))) :
    ∃ N : ℕ, ∀ π : SmRep (MGL n K × MGL m F), π.Irred →
      FiniteDimensional ℂ (π.fixed J) ∧ Module.finrank ℂ (π.fixed J) ≤ N := by
  obtain ⟨u, hu, v, hv, h⟩ := (mem_nhds_prod_iff (x := 1) (y := 1)).mp (hJ.mem_nhds J.one_mem)
  obtain ⟨a, ha, hk⟩ := exists_congrK_subset hu
  obtain ⟨b, hb, hf⟩ := exists_congrK_subset hv
  obtain ⟨_, _, ⟨c⟩⟩ := exists_cartanCone n K ha
  obtain ⟨_, _, ⟨d⟩⟩ := exists_cartanCone m F hb
  exact cone_bound (c.prod d) (fun _ hx => h ⟨hk hx.1, hf hx.2⟩)

theorem Irred.admissible_prod_mgl {π : SmRep (MGL n K × MGL m F)} (hπ : π.Irred) :
    π.Admissible :=
  fun J hJ => ((uniform_prod_mgl J hJ).choose_spec π hπ).1

end OAI.NumberTheory.Langlands.SmRep
