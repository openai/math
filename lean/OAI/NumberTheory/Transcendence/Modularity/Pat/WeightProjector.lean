module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmAveraging

/-!
# Projector adapted to a single test vector

Given a test representation t of a compact open subgroup and
a vector v, some finite sum of translates always acts on
t.kernel-invariants as a projector onto evaluations of t-intertwiners
at v. This lets us restrict interpolation arguments to packets passing
a type test.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.Weight

open Representation MonoidAlgebra

variable {G k : Type} [Group G] [Field k]

lemma act_fixed_normal (σ : Rep.{0} k G) (K : Subgroup G) [hK : K.Normal]
    (z : k[G]) {x : σ} (hx : x ∈ σ.Fixed K) :
    σ.ρ.asAlgebraHom z x ∈ σ.Fixed K := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    rw [asAlgebraHom_of]
    refine σ.mem_Fixed.mpr fun a ha => ?_
    rw [← Module.End.mul_apply, ← map_mul,
      show a * g = g * (g⁻¹ * a * g) by group,
      map_mul, Module.End.mul_apply, σ.mem_Fixed.mp hx _ (hK.conj_mem' a ha g)]
  | add _ _ i j =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem i j
  | smul _ _ i =>
    rw [map_smul, LinearMap.smul_apply]
    exact (σ.Fixed K).smul_mem _ i

lemma exists_vec_projector [CharZero k] (τ : Rep.{0} k G) (v : τ)
    (K : Subgroup G) [Finite (G ⧸ K)] [K.Normal]
    (hK : ∀ g ∈ K, ∀ w, τ.ρ g w = w) :
    ∃ z : k[G], τ.ρ.asAlgebraHom z v = v ∧
      ∀ (σ : Rep.{0} k G), ∀ x ∈ σ.Fixed K,
        ∃ f : τ.Hom' σ, f v = σ.ρ.asAlgebraHom z x := by
  let V := LinearMap.applyₗ v ∘ₗ τ.ρ.asAlgebraHom.toLinearMap
  obtain ⟨i, hi⟩ := V.rangeRestrict.exists_rightInverse_of_surjective V.range_rangeRestrict
  obtain ⟨L, rfl⟩ := i.exists_extend
  have hL (g : G) : τ.ρ.asAlgebraHom (L (τ.ρ g v)) v = τ.ρ g v :=
    have h : τ.ρ g v ∈ LinearMap.range V :=
      ⟨of k G g, LinearMap.congr_fun (τ.ρ.asAlgebraHom_of g) v⟩
    congrArg Subtype.val (LinearMap.congr_fun hi ⟨_, h⟩)
  let := Fintype.ofFinite (G ⧸ K)
  let n : k := Fintype.card (G ⧸ K)
  refine ⟨n⁻¹ • (∑ g : G ⧸ K, of k G g.out * L (τ.ρ g.out⁻¹ v)), ?_, ?_⟩
  · simp only [map_smul, map_sum, map_mul, asAlgebraHom_of, LinearMap.smul_apply,
      LinearMap.sum_apply, Module.End.mul_apply, hL]
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      Finset.sum_const, Finset.card_univ]
    have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hn, one_smul]
  intro σ x hx
  let F : τ →ₗ[k] σ := LinearMap.applyₗ x ∘ₗ σ.ρ.asAlgebraHom.toLinearMap ∘ₗ L
  have hF (g : G) (hg : g ∈ K) : (τ.ρ.linHom σ.ρ) g F = F := LinearMap.ext fun w => by
    rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hK _ (K.inv_mem hg)]
    exact σ.mem_Fixed.mp (act_fixed_normal σ K (L w) hx) _ hg
  let F' := n⁻¹ • ∑ g : G ⧸ K, (τ.ρ.linHom σ.ρ) g.out F
  have hF' : F' ∈ (τ.ρ.linHom σ.ρ).invariants :=
    Submodule.smul_mem _ _ (coset_sum_invariant _ hF)
  refine ⟨invariantsEquivIntertwiningMap _ _ ⟨F', hF'⟩, ?_⟩
  change F' v = _
  simp only [F', linHom_apply, map_smul, map_sum, map_mul, asAlgebraHom_of,
    LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

lemma test_projector [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G]
    (t : Test k G) (v : t.rep) :
    ∃ z : k[t.H], t.rep.ρ.asAlgebraHom z v = v ∧
      ∀ (π : Rep.{0} k G), ∀ x ∈ π.Fixed t.ker,
        ∃ f : t.Hom π, f v = (π.res' t.H).ρ.asAlgebraHom z x := by
  have := t.co.compactSpace
  have := t.ρ.ker.quotient_finite_of_isOpen (t.lc.isOpen_fiber _)
  have hk : ∀ g ∈ t.ρ.ker, ∀ w, t.rep.ρ g w = w := by
    rintro g (hg : t.ρ g = 1) w
    rw [Test.rep_ρ_apply, hg, Matrix.one_mulVec]
  obtain ⟨z, he, h⟩ := exists_vec_projector t.rep v t.ρ.ker hk
  refine ⟨z, he, fun π x hx => h (π.res' _) x ((Rep.mem_Fixed _).mpr ?_)⟩
  exact fun g hg => π.mem_Fixed.mp hx _ (t.mem_ker.mpr ⟨g.prop, hg⟩)


end Pat.Weight
end OAI.NumberTheory.Transcendence.Modularity
