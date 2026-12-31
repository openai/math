module

public import OAI.RepresentationTheory.Langlands.CartanCone.ConeAverage
import OAI.NumberTheory.Langlands.SmRep.Density

/-!
# Uniform admissibility from a Cartan cone

A density-theorem lower bound on simultaneous orbits matches our
tangent-method upper bound up to a constant. No prior admissibility needed.
-/

public section

namespace OAI.RepresentationTheory.Langlands.CartanCone

open NumberTheory.Langlands

open Filter Module Submodule TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SeparableSpace G] {J : Subgroup G} {ι : Type} [Fintype ι]
  (c : CartanCone J ι) {π : SmRep G} (hπ : π.Irred)

section

variable {α : Type} [Fintype α] {x : α → π}
  (hx : LinearIndependent ℂ x) (hfix : ∀ i, x i ∈ π.fixed J)

include hπ hx hfix

private lemma eventual_mem (y : α → π) :
    ∀ᶠ n in atTop, ∀ g ∈ c.ball n, (fun i => π.avg J (π.ρ g (y i))) ∈ c.tuples x (2*n) := by
  obtain ⟨T, hT⟩ := ((Basis.span hx).constr ℂ y).exists_extend
  obtain ⟨β, _, b, h, he⟩ := hπ.density hπ.scalarEnd T (Set.finite_range x)
  have hb : ∀ᶠ n in atTop, ∀ j, h j ∈ c.ball n := by
    refine eventually_all.mpr (fun j => ?_)
    obtain ⟨n, hn⟩ := c.exists_mem (h j)
    exact eventually_atTop.mpr ⟨n, fun _ hmn => c.mono hmn hn⟩
  filter_upwards [hb] with n hn g hg
  have hid : (fun i => π.avg J (π.ρ g (y i))) =
      ∑ j, b j • (fun i => c.A π (g * h j) (x i)) := by
    ext i
    have ht := DFunLike.congr_fun hT ((Basis.span hx) i)
    rw [Basis.constr_basis, Basis.span_apply] at ht
    change T (x i) = _ at ht
    simp only [← ht, ← he (x i) (Set.mem_range_self _), map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, A_apply, π.avg_fixed c.compact (hfix i), π.ρ_mul]
  rw [hid, two_mul]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (subset_span ⟨_, c.mul_mem hg (hn j), rfl⟩))

private lemma eventual_entries [DecidableEq α] (i : α) :
    ∀ᶠ n in atTop,
      c.entries x n ≤ (c.tuples x (2*n)).comap (LinearMap.single ℂ (fun _ => π) i) := by
  filter_upwards [eventually_all.mpr (fun j => eventual_mem c hπ hx hfix (Pi.single i (x j)))]
    with n hn
  refine span_le.mpr ?_
  rintro _ ⟨g, hg, j, rfl⟩
  show (Pi.single i (c.A π g (x j)) : α → π) ∈ c.tuples x (2*n)
  convert hn j g hg using 1
  ext k
  by_cases h : k = i
  · subst k
    simp [A_apply, π.avg_fixed c.compact (hfix j)]
  · simp [h]

/-- Density-theorem lower bound. -/
lemma lower :
    ∀ᶠ n in atTop, Fintype.card α * finrank ℂ (c.entries x n) ≤
      finrank ℂ (c.tuples x (2*n)) := by
  classical
  filter_upwards [eventually_all.mpr (eventual_entries c hπ hx hfix)] with n hn
  let f := LinearMap.compLeft (c.entries x n).subtype α
  have hf (y) : f y ∈ c.tuples x (2*n) := by
    rw [← Finset.univ_sum_single (f y)]
    exact Submodule.sum_mem _ (fun i _ => hn i (y i).property)
  have hi : Function.Injective (f.codRestrict _ hf) := by
    intro y z e
    exact funext fun i => Subtype.ext (congrFun (congrArg Subtype.val e) i)
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

lemma card_le {s} (hs : c.IsCover s) :
    Fintype.card α ≤ s.card * s.card * 2 ^ Fintype.card ι := by
  cases isEmpty_or_nonempty α
  · simp
  obtain ⟨i⟩ := ‹Nonempty α›
  obtain ⟨n, hn⟩ := (c.lower hπ hx hfix).exists
  have hm : x i ∈ c.entries x n := subset_span ⟨1, c.one_mem _, i, by
    rw [A_apply, π.ρ_one, π.avg_fixed c.compact (hfix i), π.avg_fixed c.compact (hfix i)]⟩
  have : Nontrivial (c.entries x n) :=
    ⟨⟨⟨_, hm⟩, 0, fun e => hx.ne_zero i (congrArg Subtype.val e)⟩⟩
  exact Nat.le_of_mul_le_mul_right (hn.trans (c.upper x hs n)) finrank_pos

end

include c

/-- Uniform admissibility at J. -/
theorem uniform :
    ∃ N : ℕ, ∀ σ : SmRep G, σ.Irred →
      FiniteDimensional ℂ (σ.fixed J) ∧ finrank ℂ (σ.fixed J) ≤ N := by
  obtain ⟨s, hs⟩ := c.exists_cover
  let N := s.card * s.card * 2 ^ Fintype.card ι
  refine ⟨N, fun σ hσ => ?_⟩
  let I := Free.ChooseBasisIndex ℂ (σ.fixed J)
  let b : Basis I ℂ (σ.fixed J) := Free.chooseBasis _ _
  have hb := b.linearIndependent.map' _ (ker_subtype _)
  have : Finite I := by
    by_contra! hi
    have h := c.card_le hσ
      (hb.comp _ ((Infinite.natEmbedding I).injective.comp
        (Fin.val_injective (n := N+1)))) (fun _ => (b _).property) hs
    rw [Fintype.card_fin] at h
    exact Nat.not_succ_le_self N h
  let := Fintype.ofFinite I
  rw [finrank_eq_card_basis b]
  exact ⟨Finite.of_basis b, c.card_le hσ hb (fun i => (b i).property) hs⟩

end OAI.RepresentationTheory.Langlands.CartanCone
