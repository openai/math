module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Leopoldt
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Centered
import OAI.NumberTheory.Transcendence.Shared.Matrix.RankMinor
import OAI.NumberTheory.Transcendence.Basic

/-!
# Leopoldt via specialization

Specialize to the centered archimedean log. On units the centering
term vanishes, so Dirichlet's theorem gives the desired rank.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open NumberField PadicComplex

variable {F : Type} [Field F] [NumberField F]
  {ι : Type}

private lemma arch_centered_unit (σ : F →ₐ[ℚ] ℂ) (u : (𝓞 F)ˣ) :
    logCentered (σ u) = Real.log ‖σ u‖ := by
  have hu : |Algebra.norm ℚ (u : F)| = 1 := isUnit_iff_norm.mp u.isUnit
  rw [logCentered, logMean_apply]
  rcases (abs_eq (by norm_num)).mp hu with he | he <;> simp [he]

/-- Compare ranks on families of units, using all embeddings. -/
private lemma rank_arch_le (hs : Specialization) (p : ℕ) [Fact p.Prime]
    [Fintype ι] (ε : ι → (𝓞 F)ˣ) :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ) i => Real.log ‖σ (ε i)‖).rank ≤
    (Matrix.of fun (τ : F →ₐ[ℚ] ℂ_[p]) i => log (τ (ε i))).rank := by
  let j : qbar →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  let σbar (σ : F →ₐ[ℚ] ℂ) : F →+* qbar :=
    σ.toRingHom.codRestrict qbar (fun x =>
      mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom σ))
  let τ (σ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ_[p] :=
    (j.toRingHom.comp (σbar σ)).toRatAlgHom
  obtain ⟨φ, hφ⟩ := specialize_centered hs j.toRingHom
  have alg (σ) (i) : IsAlgebraic ℚ (τ σ (ε i)) :=
    (Algebra.IsAlgebraic.isAlgebraic _).algHom (τ σ)
  let M := Matrix.of fun σ i => logElt _ (alg σ i)
  have he : M.map φ.toRingHom = Matrix.of fun σ i => Real.log ‖σ (ε i)‖ := by
    ext σ i
    exact (hφ (σbar σ (ε i)) ((map_ne_zero _).mpr (Units.coe_ne_zero _))
      (alg σ i)).trans
      (arch_centered_unit σ (ε i))
  rw [← he]
  refine (M.rank_map_le_of_injective (logRing p ℚ).val.toRingHom φ.toRingHom
    Subtype.val_injective).trans ?_
  let N := Matrix.of fun (e : F →ₐ[ℚ] ℂ_[p]) i => log (e (ε i))
  have hm : M.map (logRing p ℚ).val.toRingHom = N.submatrix τ id := rfl
  rw [hm]
  exact N.rank_submatrix_le τ id


open NumberField.Units NumberField.Units.dirichletUnitTheorem

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

private lemma dirichlet_independent
    (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ torsion F)))
    (hB : ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) :
    LinearIndependent ℝ (fun i => logEmbedding F (Additive.ofMul (ε i))) := by
  classical
  let b := B.map (logEmbeddingEquiv F)
  convert! (b.ofZLatticeBasis ℝ (unitLattice F)).linearIndependent
  rw [Module.Basis.ofZLatticeBasis_apply]
  unfold b
  rw [Module.Basis.map_apply, ← hB]
  exact (logEmbeddingEquiv_apply F _).symm

private lemma rank_of_dirichlet_independent [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (hli : LinearIndependent ℝ (fun i => logEmbedding F (Additive.ofMul (ε i)))) :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ) i => Real.log ‖σ (ε i)‖).rank = Fintype.card ι := by
  rw [Matrix.rank_eq_finrank_span_cols]
  symm
  refine linearIndependent_iff_card_eq_finrank_span.mp ?_
  let T : ((F →ₐ[ℚ] ℂ) → ℝ) →ₗ[ℝ] logSpace F :=
    { toFun := fun f w => w.val.mult * f w.val.embedding.toRatAlgHom
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  apply LinearIndependent.of_comp T
  refine (congrArg (fun x : ι → logSpace F => LinearIndependent ℝ x) ?_).mp hli
  funext i w
  change _ = w.val.mult * Real.log ‖w.val.embedding (ε i)‖
  rw [logEmbedding_component, InfinitePlace.norm_embedding_eq]

public theorem Leopoldt.assemblyStep : Specialization → Leopoldt := by
  intro hs F _ _ p hp ι _ ε B hB
  have he := Module.finrank_eq_card_basis B
  have hcard : Units.rank F = Fintype.card ι := (finrank_modTorsion F).symm.trans he
  rw [hcard]
  exact le_antisymm (Matrix.rank_le_card_width _)
    ((rank_of_dirichlet_independent ε (dirichlet_independent ε B hB)).ge.trans
      (rank_arch_le hs p ε))

/-- Leopoldt in particular on the fundamental units chosen by mathlib. -/
public lemma Leopoldt.fundSystem (h : Leopoldt) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (Units.fundSystem F i))).rank =
      Units.rank F :=
  h F p _ _ (basisModTorsion F) (fundSystem_mk F)

end OAI.NumberTheory.Transcendence.PadicLogarithms
