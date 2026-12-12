module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat

/-! # Projective-space cohomology (spec)

Ranks over ℚ and behavior under coordinate embeddings.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.Betti

/-- Cohomology of projective spaces over a given base. -/
structure ProjectiveData {S : Scheme.{0}} (s : S.pt ℂ) : Prop where
  finite (ι : Type) [Finite ι] (i : ℤ) :
    Module.Finite ℚ (cohom ℚ ((rel ι S).pt s) i)
  finrank (ι : Type) [Finite ι] (i : ℤ) :
    Module.finrank ℚ (cohom ℚ ((rel ι S).pt s) i) =
      if 0 ≤ i ∧ Even i ∧ i < 2 * Nat.card ι then 1 else 0
  surjective {ι κ : Type} [Finite ι] [Finite κ] (e : ι ↪ κ) (i : ℤ) :
    Function.Surjective (pullH ℚ ((relEmb S e).an s) i)

/-- Projective-space cohomology theorem. -/
def ProjectiveRanks : Prop := ∀ {S : Scheme.{0}} (s : S.pt ℂ), ProjectiveData s

namespace ProjectiveData

variable {S : Scheme.{0}} {s : S.pt ℂ} (h : ProjectiveData s)
  {ι κ : Type} [Finite ι] [Finite κ]

include h

lemma bijective (e : ι ↪ κ) (i : ℤ) (hi : i < 2 * Nat.card ι) :
    Function.Bijective (pullH ℚ ((relEmb S e).an s) i) := by
  have := h.finite ι i
  have := h.finite κ i
  have hk : i < 2 * Nat.card κ := by
    have := Nat.card_le_card_of_injective _ e.injective
    omega
  refine ⟨?_, h.surjective e i⟩
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact h.surjective e i
  · simp only [h.finrank, hi, hk]

lemma finrank_even (σ : Type) [Finite σ] (n : ℕ) (hn : n < Nat.card σ) :
    Module.finrank ℚ (cohom ℚ ((rel σ S).pt s) (2 * n)) = 1 := by
  rw [h.finrank, ite_eq_left]
  exact ⟨by omega, even_two_mul _, by omega⟩

lemma subsingleton (i : ℤ) (hi : ¬ (0 ≤ i ∧ Even i ∧ i < 2 * Nat.card ι)) :
    Subsingleton (cohom ℚ ((rel ι S).pt s) i) := by
  have := h.finite ι i
  exact (Module.finrank_zero_iff (R := ℚ)).mp ((h.finrank ι i).trans (ite_eq_right hi))

/-- Restriction is independent of coordinate embedding. -/
lemma pull_eq (e f : ι ↪ κ) (i : ℤ) :
    pullH ℚ ((relEmb S e).an s) i = pullH ℚ ((relEmb S f).an s) i := by
  refine LinearMap.ext fun x => ?_
  by_cases hi : i < 2 * Nat.card ι
  case neg => exact (h.subsingleton i (fun he => hi he.2.2)).elim _ _
  -- Double the source coordinates, and extend both embeddings by the identity
  -- on the second summand.
  let l : κ ↪ κ ⊕ ι := .inl
  let l' : ι ↪ ι ⊕ ι := .inl
  let r : ι ↪ ι ⊕ ι := .inr
  let en := Function.Embedding.sumMap e (.refl ι)
  let fn := Function.Embedding.sumMap f (.refl ι)
  obtain ⟨y, rfl⟩ := h.surjective l i x
  have hbig : pullH ℚ ((relEmb S en).an s) i y = pullH ℚ ((relEmb S fn).an s) i y := by
    apply (h.bijective r i hi).1
    simp only [← pullH_comp_apply, ← SFT.comp_an, ← relEmb_trans]
    rfl
  simp only [← pullH_comp_apply, ← SFT.comp_an, ← relEmb_trans]
  change pullH ℚ ((relEmb S (l'.trans en)).an s) i y =
    pullH ℚ ((relEmb S (l'.trans fn)).an s) i y
  simp only [relEmb_trans, SFT.comp_an, pullH_comp_apply, hbig]

end ProjectiveData

end OAI.NumberTheory.Transcendence.Betti
