module

public import OAI.NumberTheory.Langlands.HasRankExact

/-! # Rank over a subquotient -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def subquotInclusion (p q : Submodule R M) :
    q ⧸ p.comap q.subtype →ₗ[R] M ⧸ p :=
  mapQ _ _ _ le_rfl

lemma subquotInclusion_mk (p q : Submodule R M) (x : q) :
    subquotInclusion p q ((p.comap q.subtype).mkQ x) = p.mkQ x := rfl

lemma injective_subquotInclusion (p q : Submodule R M) :
    Function.Injective (subquotInclusion p q) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := (p.comap q.subtype).mkQ_surjective x
  rw [subquotInclusion_mk]
  simp

variable {p q : Submodule R M}

lemma exact_subquotInclusion (h : p ≤ q) :
    Function.Exact (subquotInclusion p q) (factor h) := by
  intro x
  constructor
  · obtain ⟨x, rfl⟩ := p.mkQ_surjective x
    rw [factor_mk]
    intro hx
    have hx : x ∈ q := by simpa using hx
    exact ⟨(p.comap q.subtype).mkQ ⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := (p.comap q.subtype).mkQ_surjective y
    rw [subquotInclusion_mk, factor_mk]
    simp

lemma hasRank_quot_top (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    HasRank R (M ⧸ (⊤ : Submodule R M)) 0 := by
  simpa using (HasRank.of_basis
    (Module.Basis.empty (ι := Empty) (R := R) (M := M ⧸ (⊤ : Submodule R M))))

namespace HasRank

variable {m n : ℕ}

lemma subquot (hp : HasRank R (M ⧸ p) n) (hq : HasRank R (M ⧸ q) m)
    (h : p ≤ q) :
    HasRank R (q ⧸ p.comap q.subtype) (n - m) :=
  hp.of_exact_left hq (exact_subquotInclusion h)
    (injective_subquotInclusion ..) (factor_surjective h)

lemma nested (hq : HasRank R (M ⧸ q) m) (hs : HasRank R (q ⧸ p.comap q.subtype) n)
    (h : p ≤ q) :
    HasRank R (M ⧸ p) (m + n) := by
  rw [add_comm]
  exact hs.of_exact hq (exact_subquotInclusion h)
    (injective_subquotInclusion ..) (factor_surjective h)

lemma map_nested (hq : HasRank R (M ⧸ q) m) {p' : Submodule R q}
    (hs : HasRank R (q ⧸ p') n) :
    HasRank R (M ⧸ p'.map q.subtype) (m + n) :=
  hq.nested (by rw [comap_map_eq_of_injective q.injective_subtype]; exact hs)
    (map_subtype_le _ _)

end HasRank
end OAI.NumberTheory.Langlands
