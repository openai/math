module
public import OAI.Yamabe.Dirac.Operator
public import OAI.Yamabe.Manifolds.Gram.Trace
import Mathlib.Tactic.Module

namespace OAI

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open ContinuousLinearMap

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)} {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {ς : E →L[ℝ] T →L[ℝ] S}
  {θ : Solder X E}
variable {g : Gram S} {h : Gram T}

/-! ## Clifford algebra -/

lemma Clifford.polarize (hc : Clifford σ ς) (e f : E) (u : S) :
    ς e (σ f u) + ς f (σ e u) = -((2 * ⟪e, f⟫) • u) := by
  have z := hc (e+f) u
  rw [norm_add_sq_real] at z
  simp only [map_add, add_apply, hc _ u] at z
  linear_combination (norm := module) z

lemma Clifford.injective (hc : Clifford σ ς) {e : E} (he : e ≠ 0) :
    Function.Injective (σ e) := by
  intro x y h
  replace h := congrArg (ς e) h
  rw [hc, hc, neg_inj] at h
  exact smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he)) h

lemma Clifford.surjective (hc : Clifford σ ς) {e : E} (he : e ≠ 0) :
    Function.Surjective (ς e) := by
  intro u
  exact ⟨σ e (-((‖e‖^2)⁻¹ • u)), by
    rw [hc, smul_neg, neg_neg, smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))]⟩

lemma AdjointSymbols.isometry (a : AdjointSymbols rot ρ τ σ ς g h)
    (hc : Clifford σ ς) (e : E) (u v : S) :
    h (σ e u) (σ e v) = ‖e‖ ^ 2 * g u v := by
  rw [a.skew, hc, map_neg, map_smul, neg_neg, smul_eq_mul]

lemma AdjointSymbols.principalSymbol_skew (a : AdjointSymbols rot ρ τ σ ς g h)
    (θ : Solder X E) (x : X) (ξ) (u v) :
    h (principalSymbol σ θ x ξ u) v = -g u (principalSymbol ς θ x ξ v) :=
  a.skew _ _ _

/-! ## Connection dependence -/

section
variable [LieGroup K] [CompleteSpace S]

lemma operatorWithin_add_conn (σ : E →L[ℝ] S →L[ℝ] T) (θ : Solder X E)
    (ρ : K →G (S ≃L[ℝ] S)) (P : Bundle X K) (A a : Connection X K) (v : X → S)
    (s : Set X) (x : X) :
    operatorWithin σ θ ρ P (A+a) v s x = operatorWithin σ θ ρ P A v s x +
      contract σ (θ x) (ρ.dLie.flip (v x) ∘L a x) := by
  unfold operatorWithin
  rw [← map_add]
  congr 1
  ext e
  simp only [Bundle.covariantDerivativeWithin, add_apply, flip_apply, Connection.push, comp_apply, Pi.add_apply,
    map_add, add_assoc]

end

lemma contract_precomp (σ : E →L[ℝ] S →L[ℝ] T)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : G →L[ℝ] F} (hi : ι.IsInvertible) (θ : F →L[ℝ] E) (a : F →L[ℝ] S) :
    contract σ (θ ∘L ι) (a ∘L ι) = contract σ θ a := by
  obtain ⟨e, rfl⟩ := hi
  rw [contract_apply, contract_apply, inverse_comp_equiv]
  congr 1
  ext
  simp

/-! ## Symbol in solder metric -/

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {x : X}

lemma principalSymbol_eq (σ : E →L[ℝ] S →L[ℝ] T) (hi : (θ x).IsInvertible) (ξ u) :
    principalSymbol σ θ x ξ u = σ (θ x ((θ.metric x).inverse ξ)) u := by
  have ha : IsGramIso (θ.metric x) (Gram.std E) (θ x) := .of_pull _ hi
  rw [principalSymbol, ha.sharp_natural (ha.isGram_of_target (.std E)) (l := ξ) ?_]
  intro v
  rw [comp_apply, hi.inverse_apply_self]

lemma principalSymbol_of_flat (σ : E →L[ℝ] S →L[ℝ] T) (hi : (θ x).IsInvertible) (f u) :
    principalSymbol σ θ x (θ.metric x f) u = σ (θ x f) u := by
  have hg : IsGram (θ.metric x) := (IsGram.std E).pull hi.injective
  rw [principalSymbol_eq _ hi, hg.inverse_apply]

lemma Clifford.principalSymbol_injective (hc : Clifford σ ς) (hi : (θ x).IsInvertible)
    {ξ : F →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (principalSymbol σ θ x ξ) := by
  have hg : IsGram (θ.metric x) := (IsGram.std E).pull hi.injective
  intro u v huv
  rw [principalSymbol_eq _ hi, principalSymbol_eq _ hi] at huv
  refine hc.injective ?_ huv
  simpa using hi.injective.ne (hg.isInvertible.inverse.injective.ne hξ)

lemma Clifford.principalSymbol_surj (hc : Clifford σ ς) (hi : (θ x).IsInvertible)
    {ξ : F →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Surjective (principalSymbol ς θ x ξ) := by
  have hg : IsGram (θ.metric x) := (IsGram.std E).pull hi.injective
  have hne : θ x ((θ.metric x).inverse ξ) ≠ 0 := by
    simpa using hi.injective.ne (hg.isInvertible.inverse.injective.ne hξ)
  intro u
  obtain ⟨v, hv⟩ := hc.surjective hne u
  exact ⟨v, (principalSymbol_eq _ hi _ _).trans hv⟩

lemma Clifford.principalSymbol_comp (hc : Clifford σ ς) (hi : (θ x).IsInvertible) (ξ u) :
    principalSymbol ς θ x ξ (principalSymbol σ θ x ξ u) = -(ξ ((θ.metric x).inverse ξ) • u) := by
  have hg : IsGram (θ.metric x) := (IsGram.std E).pull hi.injective
  rw [principalSymbol_eq _ hi, principalSymbol_eq _ hi, hc, ← real_inner_self_eq_norm_sq]
  change -(θ.metric x ((θ.metric x).inverse ξ) _ • u) = _
  rw [hg.apply_inverse]

end

/-! ## Contractions -/

variable [FiniteDimensional ℝ E]

section
variable {ι : Type*} [Fintype ι]

lemma contractSymbol_frame {b : ι → E} (hb : IsGramFrame (Gram.std E) b)
    (σ : E →L[ℝ] S →L[ℝ] T) (a) :
    contractSymbol σ a = ∑ i, σ (b i) (a (b i)) := by
  rw [contractSymbol, comp_apply, hb.trace]
  rfl

lemma contractSymbol_apply (b : OrthonormalBasis ι ℝ E) (σ : E →L[ℝ] S →L[ℝ] T) (a) :
    contractSymbol σ a = ∑ i, σ (b i) (a (b i)) :=
  contractSymbol_frame (.std b) _ _

lemma contract_apply_sum (b : OrthonormalBasis ι ℝ E)
    (σ : E →L[ℝ] S →L[ℝ] T) (θ : F →L[ℝ] E) (a) :
    contract σ θ a = ∑ i, σ (b i) (a (θ.inverse (b i))) := by
  rw [contract_apply, contractSymbol_apply b]
  rfl

lemma operatorWithin_apply [LieGroup K] [CompleteSpace S] (b : OrthonormalBasis ι ℝ E)
    (σ : E →L[ℝ] S →L[ℝ] T) (θ : Solder X E) (ρ : K →G (S ≃L[ℝ] S))
    (P A v s x) :
    operatorWithin σ θ ρ P A v s x =
      ∑ i, σ (b i) ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x ((θ x).inverse (b i))) :=
  contract_apply_sum b _ _ _

end

lemma contract_smulRight (σ : E →L[ℝ] S →L[ℝ] T)
    (θ : Solder X E) (x) (ξ : F →L[ℝ] ℝ) (u) :
    contract σ (θ x) (ξ.smulRight u) = principalSymbol σ θ x ξ u := by
  let b := stdOrthonormalBasis ℝ E
  rw [contract_apply_sum b, principalSymbol, (IsGramFrame.std b).sharp, map_sum, sum_apply]
  simp only [smulRight_apply, map_smul, comp_apply, smul_apply]

lemma EquivariantSymbol.contractSymbol_map (he : EquivariantSymbol rot ρ τ σ) (k : K)
    {a a' : E →L[ℝ] S} (ha : ∀ e, a' (rot k e) = ρ k (a e)) :
    contractSymbol σ a' = τ k (contractSymbol σ a) := by
  let b := stdOrthonormalBasis ℝ E
  have hr : IsGramIso (Gram.std E) (Gram.std E) (rot k).toContinuousLinearMap :=
    ⟨isInvertible_equiv, he.orth k⟩
  rw [contractSymbol_frame ((IsGramFrame.std b).map hr), contractSymbol_apply b, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change σ (rot k (b i)) (a' (rot k (b i))) = _
    rw [ha, he.equiv]

lemma EquivariantSymbol.contract_map (he : EquivariantSymbol rot ρ τ σ) (k : K)
    (θ : F →L[ℝ] E) (a : F →L[ℝ] S) :
    contract σ ((rot k).toContinuousLinearMap ∘L θ)
      ((ρ k).toContinuousLinearMap ∘L a) = τ k (contract σ θ a) := by
  rw [contract_apply, contract_apply, inverse_equiv_comp]
  exact he.contractSymbol_map k fun e ↦ by simp

/-! ## Flux -/

/-- Algebraic flux pairing, used for the Green identity. -/
def current (σ : E →L[ℝ] S →L[ℝ] T) (h : Gram T) : S →L[ℝ] T →L[ℝ] E :=
  compL ℝ T _ E (Gram.std E).inverse ∘L h.precompL E ∘L σ.flip

lemma gram_current (σ : E →L[ℝ] S →L[ℝ] T) (h : Gram T) (e : E) (u v) :
    Gram.std E e (current σ h u v) = h (σ e u) v := by
  rw [(IsGram.std E).symm]
  change Gram.std E ((Gram.std E).inverse _) _ = _
  rw [(IsGram.std E).apply_inverse]
  rfl

lemma current_flux (σ : E →L[ℝ] S →L[ℝ] T) (h : Gram T)
    (θ : Solder X E) (x : X) (ξ : F →L[ℝ] ℝ) (u v) :
    ξ ((θ x).inverse (current σ h u v)) = h (principalSymbol σ θ x ξ u) v := by
  rw [principalSymbol, ← gram_current, (IsGram.std E).apply_inverse]
  rfl

lemma AdjointSymbols.current_equiv (a : AdjointSymbols rot ρ τ σ ς g h) (k : K) (u v) :
    current σ h (ρ k u) (τ k v) = rot k (current σ h u v) := by
  have ho (e f : E) : Gram.std E (rot k e) (rot k f) = Gram.std E e f := a.orth k _ _
  refine (IsGram.std E).ext_right fun z ↦ ?_
  obtain ⟨e, rfl⟩ := (rot k).surjective z
  rw [ho, gram_current, gram_current, a.equiv, a.iso']

end Yamabe.Dirac

end

end

end OAI
