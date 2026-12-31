module

public import OAI.NumberTheory.Langlands.LFieldCountable
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! A field with two or more infinite places. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wander

open NumberField InfinitePlace Polynomial

theorem two_places : ∃ F : GField, Nontrivial (InfinitePlace F) := by
  have t : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
  have d : (cyclotomic 5 (AlgClosure ℚ)).degree ≠ 0 := by rw [degree_cyclotomic,t]; norm_num
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_root _ d
  have p : IsPrimitiveRoot ζ 5 := isRoot_cyclotomic_iff.mp hζ
  obtain ⟨F,y,rfl⟩ := GField.exists_emb ζ
  have py := p.of_map_of_injective F.emb.injective
  have l := minpoly.natDegree_le (A := ℚ) y
  rw [← cyclotomic_eq_minpoly_rat py (by decide), natDegree_cyclotomic, t,
    ← card_add_two_mul_card_eq_rank] at l
  refine ⟨F, Fintype.one_lt_card_iff_nontrivial.mp ?_⟩
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

end OAI.NumberTheory.Langlands.FundamentalCurve.Wander
