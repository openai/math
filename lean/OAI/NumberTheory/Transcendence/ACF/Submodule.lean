module

public import OAI.NumberTheory.Transcendence.ACF.Algebra

/-! # Symbolic submodules in ACF

Submodules represented by membership test, as for sets.
Rules for basic operations; also linear independence of a finite family.
To quantify over subspaces, assume `getE (finrank k V)`, `FiniteDimensional k V`,
and `vectorSym` (vector space operations needed in the proof).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.ACF

open Effective Module

instance SRep.submodule {w : World} {k V : Type} [SRep w V] [Semiring k]
    [AddCommMonoid V] [Module k V] : SRep w (Submodule k V) :=
  SRep.via (fun L ↦ (L : Set V))

def vectorSym (w : World) (k V : Type) [SRep w k] [SRep w V]
    [Zero k] [Zero V] [Add V] [SMul k V] :=
  present w k ∧ₑ present w V ∧ₑ equality w k ∧ₑ equality w V ∧ₑ
    constSym w (0 : k) ∧ₑ addSym w V ∧ₑ mapper₂ w (fun (a : k) (v : V) ↦ a • v)

namespace SubmoduleRules

local macro "B " w:ident k:ident v:ident ", " t:term : term =>
  `(ALL ($w:ident : World) ($k:ident $v:ident : Type) [SRep $w $v]
      [Semiring $k] [AddCommMonoid $v] [Module $k $v], $t)

@[effect] lemma sd_coe : Can (B w k V, mapper w (fun L : Submodule k V ↦ (L : Set V))) := by
  eff_intro' w k V Γ L +_ +h
  eff_apply h

@[effect] lemma sd_mem : Can (B w k V, mapper₂ w (fun (L : Submodule k V) x ↦ x ∈ L)) := by
  eff_intro' w k V Γ L x
  eff_change sd Γ (x ∈ (L : Set V))
  acf_eff

variable [Logic]

@[effect] lemma equality_submodule : Can (B w k V,
    present w V ⟶ₑ equality w (Submodule k V)) := by
  eff_intro' w k V Γ L M
  rw [SetLike.ext_iff]
  acf_eff

@[effect] lemma sd_le : Can (B w k V, present w V ⟶ₑ
    mapper₂ w (fun L M : Submodule k V ↦ L ≤ M)) := by
  eff_intro' w k V Γ L M
  eff_change sd Γ (∀ x, x ∈ L → x ∈ M)
  acf_eff

@[effect] lemma sd_lt : Can (B w k V, present w V ⟶ₑ
    mapper₂ w (fun L M : Submodule k V ↦ L < M)) := by
  eff_intro' w k V Γ L M
  beta_reduce
  rw [lt_iff_le_not_ge]
  acf_eff

@[effect] lemma sd_span_range : Can (B w k V, ALL (I : Type) [ERep I] [SRep w k],
    finData I ⟶ₑ vectorSym w k V ⟶ₑ
    mapper w (fun v : I → V ↦ Submodule.span k (Set.range v))) := by
  eff_intro' w k V I Γ v
  eff_obtain l hl : listAll I
  · eff
  classical
  let := Fintype.ofList l hl
  eff_change sd Γ {x | x ∈ Submodule.span k (Set.range v)}
  simp only [Submodule.mem_span_range_iff_exists_fun]
  acf_eff

@[effect] lemma sd_linearIndependent :
    Can (ALL (w : World) (k V I : Type) [SRep w k] [SRep w V] [ERep I]
        [Ring k] [AddCommGroup V] [Module k V],
      finData I ⟶ₑ vectorSym w k V ⟶ₑ mapper w (fun v : I → V ↦ LinearIndependent k v)) := by
  eff_intro' w k V I Γ v
  eff_obtain l hl : listAll I
  · eff
  classical
  let := Fintype.ofList l hl
  beta_reduce
  rw [Fintype.linearIndependent_iff]
  acf_eff

local macro "VS " w:ident k:ident v:ident ", " t:term : term =>
  `(ALL ($w:ident : World) ($k:ident $v:ident : Type) [SRep $w $k] [SRep $w $v]
      [DivisionRing $k] [AddCommGroup $v] [Module $k $v] [FiniteDimensional $k $v],
    vectorSym $w $k $v ⟶ₑ $t)

@[effect] lemma present_submodule : Can (VS w k V,
    getE (finrank k V) ⟶ₑ present w (Submodule k V)) := by
  eff_intro' w k V
  eff_apply present_surj w (Fin (finrank k V) → V) _ (fun v ↦ Submodule.span k (Set.range v))
  · intro L
    obtain ⟨M,h⟩ := L.exists_isCompl
    exact ⟨L.projection M h ∘ finBasis k V, by
      beta_reduce
      rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_top,
        Submodule.range_projection]⟩
  all_goals acf_eff

@[effect] lemma sd_finrank_eq : Can (VS w k V,
    INPUT d : ℕ, mapper w (fun L : Submodule k V ↦ finrank k L = d)) := by
  eff_intro' w k V d Γ L
  beta_reduce
  acf_via ∃ v : Fin d → V, LinearIndependent k v ∧ Submodule.span k (Set.range v) = L
  · acf_eff
  · apply propext
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    · rintro rfl
      refine ⟨L.subtype ∘ finBasis k L,
        (finBasis k L).linearIndependent.map' _ (by simp), ?_⟩
      rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_top,
        Submodule.range_subtype]

omit [Logic] in
@[effect] lemma get_finrank_matrix :
    Can (ALL (k m n : Type) [ERep m] [ERep n] [Fintype m] [Fintype n] [DivisionRing k],
      finData m ⟶ₑ finData n ⟶ₑ getE (finrank k (Matrix m n k))) := by
  simp only [Module.finrank_matrix, Module.finrank_self]
  eff

omit [Logic] in
@[effect] lemma get_finrank_pi :
    Can (ALL (k m : Type) [ERep m] [Fintype m] [DivisionRing k],
      finData m ⟶ₑ getE (finrank k (m → k))) := by
  simp only [Module.finrank_pi]
  eff

/-- Example: subspaces of matrices. -/
example : Can (ALL (w : World) (n : Type) [ERep n] [Fintype n] (Γ : Scene w),
    finData n ⟶ₑ arity Γ ⟶ₑ INPUT d : ℕ, ALL L : Submodule w.K (Matrix n n w.K),
      sd Γ L ⟶ₑ sd Γ (∃ M < L, finrank w.K M = d)) := by acf_eff

end SubmoduleRules
end OAI.NumberTheory.Transcendence.ACF
