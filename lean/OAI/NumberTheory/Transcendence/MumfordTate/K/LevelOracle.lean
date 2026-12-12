module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ComputeLevels
public import OAI.NumberTheory.Transcendence.MumfordTate.K.Specialization
public import OAI.NumberTheory.Transcendence.MumfordTate.A.KZScope

/-!
# Level relation oracles from separators

Feed qbar relation oracle and convert along specializing separator
values and extending the coefficient field; can also specialize
additional parameters at the end.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups RSys Matrix Effective MvPolynomial
open scoped KZScope

/-- Coefficients in subfields of the period field are represented just
by their value as a period expression. -/
@[implicit_reducible] def fieldRep (K : IntermediateField qbar ℂ) : ERep K :=
  .via fun x => (x : ℂ)

attribute [local instance] fieldRep

/-- Relation oracle, also allowing subfields as coefficients. -/
def relOracle (F : Type) [Field F] [Algebra F ℂ] [ERep F]
    {σ : Type} [ERep σ] (x : σ → ℂ) : ETask :=
  FIND ps : List (MvPolynomial σ F),
    Ideal.span {p | p ∈ ps} = RingHom.ker (aeval x)

lemma can_specialize :
    Can (ALL (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra F ℂ]
      [Algebra L ℂ] [IsScalarTower F L ℂ]
      [ERep F] [ERep L] (σ τ : Type) [ERep σ] [ERep τ]
      (x : σ → ℂ),
      semiringOps L ⟶ₑ getE (algebraMap F L) ⟶ₑ
      INPUT y : τ → L, ALL _ : IntermediateField.adjoin F (Set.range y) = ⊤,
      relOracle F (Sum.elim x (algebraMap L ℂ ∘ y)) ⟶ₑ relOracle L x) := by
  eff_intro' F L σ τ x y h +o
  eff_obtain ps hp := o
  eff_use ps.map (specializeMap F y)
  · unfold specializeMap
    eff
  · rw [← ker_specialize h x, ← hp, Ideal.map_span]
    congr 1; ext; simp

local macro "FIELDS " K:ident ", " t:term : term =>
  `(ALL $K:ident : IntermediateField qbar ℂ, $t)

@[local effect] lemma can_fieldVal : Can (FIELDS K, getE (algebraMap K ℂ)) := by
  eff_intro K (_,h)
  eff_apply h

@[local effect] lemma can_fieldVal' : Can (FIELDS K, getE (fun x : K => (x : ℂ))) :=
  can_fieldVal

@[local effect] lemma can_fieldOps [KZPI] : Can (FIELDS K, semiringOps K) := by
  eff_intro K
  eff

@[local effect] lemma can_fieldAlg [KZPI] [KZAPI] : Can (FIELDS K, getE (algebraMap qbar K)) := by
  eff_intro K x
  eff_change getE (algebraMap qbar ℂ x)
  eff

open IntermediateField

@[local effect] lemma can_inclusion : Can (FIELDS D, FIELDS B, ALL h : D ≤ B,
      getE (inclusion h).toRingHom) := by
  eff_intro D B h (_,hx)
  eff_apply hx

lemma can_extend :
    Can (FIELDS D, FIELDS A, FIELDS B, ALL (_ : LinearDisjointOver D A B)
      (σ : Type) [ERep σ] (x : σ → ℂ) (_ : ∀ i, x i ∈ A),
        relOracle D x ⟶ₑ relOracle B x) := by
  eff_intro D A B h σ _ x hx o
  eff_obtain ps hp := o
  eff_use ps.map (MvPolynomial.map (inclusion h.le_right).toRingHom)
  · eff
  · rw [← ker_extend h hx, ← hp, Ideal.map_span]
    congr 1; ext; simp

variable [KZPI]

lemma can_oracle_intermediate [KZAPI] :
    Can (FIELDS D, ALL (σ τ : Type) [Fintype σ] [Fintype τ] [ERep σ] [ERep τ],
      finData σ ⟶ₑ finData τ ⟶ₑ
      INPUT (x : σ → ℂ) (y : τ → ℂ),
      ALL _ : adjoin qbar (Set.range y) = D, relOracle D x) := by
  eff_intro' D σ τ x y h
  let y' : τ → D := fun j => ⟨y j, h ▸ subset_adjoin _ _ (Set.mem_range_self _)⟩
  eff_apply can_specialize qbar D σ τ x y' (generates_top (y := y') h)
  · eff
  · eff
  · eff_intro j
    eff_change getE (y j)
    eff
  · eff_apply KZPI.oracle _ (Sum.elim x y)
    · eff
    eff_change getE (Sum.elim x y)
    eff

lemma can_ground :
    Can (FIELDS D, FIELDS B, ALL (σ τ : Type) [ERep σ] [ERep τ]
      (x : σ → ℂ),
      INPUT y : τ → ℂ,
      ALL _ : D ⊔ adjoin qbar (Set.range y) = B,
      relOracle D (Sum.elim x y) ⟶ₑ relOracle B x) := by
  eff_intro' D B σ τ x y h +o
  have le : D ≤ B := h ▸ le_sup_left
  let := (inclusion le).toAlgebra
  have : IsScalarTower D B ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let y' : τ → B := fun j => ⟨y j,
    (show adjoin qbar (Set.range y) ≤ B from h ▸ le_sup_right)
      (subset_adjoin _ _ (Set.mem_range_self _))⟩
  eff_apply can_specialize D B σ τ x y' (generates_ground le (y := y') h)
  · eff
  · eff_apply can_inclusion D B le
  · eff_intro j
    eff_change getE (y j)
    eff
  · eff_apply o

/-! ## Level oracles -/

variable [StructureTheory] [Chevalley] [ESATheory] [KZAPI]

lemma can_level :
    Can (ALL (p : Pred qbar HT) (_ : p.HasIntersection)
      (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (X : Space n) (_ : p X) (_ : X.Generic)
      (σ : Type) [Fintype σ] [ERep σ],
        finData n ⟶ₑ getE (glEntries X.P) ⟶ₑ finData σ ⟶ₑ
        INPUT (c : ℕ) (x : σ → ℂ),
        ALL _ : ∀ i, x i ∈ X.pfld,
          relOracle (p.level c).periodField x) := by
  eff_intro' p hp n X hX hg σ c x hx
  obtain ⟨_,Y,hy,hk⟩ := X.exists_level_quotient c
  eff_apply can_extend Y.pfld X.pfld _ (hp.field_level hX hy hk).2 σ x hx
  eff_obtain l hl := compute_separators n X hg c
  · eff
  · eff_apply KZPI.oracle _ (glEntries X.P)
    · eff
    eff_change getE (glEntries X.P)
    eff
  · eff
  eff_apply can_oracle_intermediate _ _ _ _ _ (Separates.adjoin X hy hk hl) <;> eff

end OAI.NumberTheory.Transcendence.MumfordTate.K
