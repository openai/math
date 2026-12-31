module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Separate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Scalar detection by lattice disjointness

If we have an additive reading in a lattice, we can obtain a real vector
lattice detector without having to construct real scalars on that lattice:
use real functionals respecting disjointness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open FundamentalCurve.Measured.TilePrices

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Lattice G]
  [IsOrderedAddMonoid G]

omit [IsOrderedAddMonoid G] in
/-- A maximal meet-centered set through `a` detects pairwise disjointness.
In particular any non-marked value is disjoint from some mark. -/
private theorem mark (a : G) (ha : 0 < a) :
    ∃ S : Set G, a ∈ S ∧ (∀ x ∈ S, 0 < x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) ∧
      ∀ x, 0 ≤ x → x ∉ S → ∃ y ∈ S, x ⊓ y ≤ 0 := by
  let P := {S : Set G | (∀ x ∈ S, 0 < x) ∧ ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S}
  have singleton : ({a} : Set G) ∈ P := by simp [P,ha]
  have ub : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc ch _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · rintro x ⟨s,hs,hx⟩; exact (hc hs).1 _ hx
    · rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩
      rcases ch.total hs ht with h | h
      · exact ⟨_, ht, (hc ht).2 x (h hx) y hy⟩
      · exact ⟨_, hs, (hc hs).2 x hx y (h hy)⟩
  obtain ⟨S,haS,hmax⟩ := zorn_subset_nonempty P ub _ singleton
  have ma : a ∈ S := haS rfl
  obtain ⟨pos,meet⟩ := hmax.prop
  refine ⟨S,ma,pos,meet,?_⟩
  intro x hx hn
  by_contra! hc
  let T := {z | ∃ y ∈ S, x ⊓ y ≤ z}
  have tp : T ∈ P := by
    constructor
    · rintro z ⟨y,hy,hz⟩
      refine lt_of_lt_of_le ?_ hz
      exact (le_inf hx (pos y hy).le).lt_of_not_ge (hc y hy)
    · rintro z ⟨y,hy,hz⟩ w ⟨v,hv,hw⟩
      exact ⟨y ⊓ v,meet y hy v hv,le_inf ((inf_le_inf le_rfl inf_le_left).trans hz)
        ((inf_le_inf le_rfl inf_le_right).trans hw)⟩
  have : S ⊆ T := fun y hy => ⟨y,hy,inf_le_right⟩
  exact hn (hmax.2 tp this ⟨a,ma,inf_le_left⟩)

/-- Read through a family of real functionals, each also
annihilating at least one of any pair disjoint in reading. -/
public theorem signal (f : V →+ G)
    (h : ∀ (v : V) (c : ℝ), ∃ n : ℕ, |f (c • v)| ≤ n • |f v|)
    {v₀ : V} (hv : f v₀ ≠ 0) :
    ∃ p : V →ₗ[ℝ] ℝ, p v₀ ≠ 0 ∧
      ∀ x y, |f x| ⊓ |f y| ≤ 0 → p x = 0 ∨ p y = 0 := by
  have ha : 0 < |f v₀| := (abs_nonneg _).lt_of_not_ge fun h =>
    hv (le_antisymm ((le_abs_self _).trans h) (neg_nonpos.mp ((neg_le_abs _).trans h)))
  obtain ⟨S,m,pos,meet,max⟩ := mark _ ha
  let N : Submodule ℝ V :=
    { carrier := {v | ∃ y ∈ S, |f v| ⊓ |y| ≤ 0}
      zero_mem' := ⟨_, m, by simp⟩
      add_mem' := by
        rintro a b ⟨y,hy,h1⟩ ⟨z,hz,h2⟩
        refine ⟨y ⊓ z,meet _ hy _ hz,?_⟩
        rw [map_add]
        apply meet_add <;> rw [abs_of_pos (pos _ (meet _ hy _ hz))]
        · exact (inf_le_inf le_rfl (inf_le_left.trans (le_abs_self _))).trans h1
        · exact (inf_le_inf le_rfl (inf_le_right.trans (le_abs_self _))).trans h2
      smul_mem' := by
        rintro c v ⟨y,hy,hv⟩
        obtain ⟨_,hc⟩ := h v c
        exact ⟨y,hy,meet_scaled hv hc⟩ }
  have hv : v₀ ∉ N := by
    rintro ⟨y,hy,hv⟩
    rw [abs_of_pos (pos _ hy)] at hv
    exact (pos _ (meet _ m _ hy)).not_ge hv
  obtain ⟨p,hv,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have kill x (hx : |f x| ∉ S) : p x = 0 := by
    have : p x ∈ N.map p := by
      obtain ⟨y,hy,h⟩ := max _ (abs_nonneg _) hx
      exact ⟨x, ⟨y,hy,by rwa [abs_of_pos (pos _ hy)]⟩, rfl⟩
    simpa [e] using this
  refine ⟨p,hv,fun x y h => ?_⟩
  by_cases hx : |f x| ∈ S
  · exact .inr (kill y fun hy => (pos _ (meet _ hx _ hy)).not_ge h)
  · exact .inl (kill x hx)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
