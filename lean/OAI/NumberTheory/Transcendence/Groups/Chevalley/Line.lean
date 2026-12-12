module

public import OAI.NumberTheory.Transcendence.Groups.Chevalley.Subspace
public import OAI.NumberTheory.Transcendence.Shared.TensorWedge

/-!
# Chevalley: line stabilizer

Plücker tensor and a positive tensor expression with a distinguished line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix TPower

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : Type} [Field K] [Algebra K ℂ]


/-- A line encoding a subspace stabilizer. -/
theorem DefinedOver.plucker_tensor {S : Submodule ℂ (n → ℂ)}
    (h : DefinedOver K (SetLike.coe S)) (r : ℕ) (hr : Module.finrank ℂ S = r) :
    ∃ v : (Fin r → n) → ℂ, IsRationalPoint K v ∧ v ≠ 0 ∧
      ∀ g : GL n ℂ, MatStable g.val S ↔ tmat (Fin r) g.val *ᵥ v ∈ ℂ ∙ v := by
  obtain ⟨A, hA, hi, rfl⟩ := h.exists_minj_range (hr.trans (Fintype.card_fin _).symm)
  have hv := wedge_ne_zero (mulVec_injective_iff.mp hi)
  refine ⟨_, fun σ hσ => ?_, hv, fun g => ?_⟩
  · exact (wedge_map A.col σ).symm.trans
      (congrArg wedge (funext fun i => hA.col i σ hσ))
  · rw [range_mulVecLin, tmat_wedge_mem_iff g.isUnit hv]
    rfl

variable (n) in
/-- Realize tensor powers in tensor expressions up to reindexing. -/
theorem TensorExpr.exists_power (e : TensorExpr) (r : ℕ) :
    ∃ (f : TensorExpr) (i : f.idx n ≃ (Fin r → e.idx n)),
      (e.Positive → f.Positive) ∧
      ∀ g : GL n ℂ, (f.eval g).val = (tmat (Fin r) (e.eval g).val).submatrix i i := by
  induction r with
  | zero =>
    refine ⟨.one, Equiv.ofUnique Unit _, fun _ => .one, fun g => ?_⟩
    ext ⟨⟩ ⟨⟩
    change (1 : Matrix Unit Unit ℂ) () () = _
    simp [tmat_apply]
  | succ r ih =>
    obtain ⟨f, i, hp, he⟩ := ih
    refine ⟨e.tens f,
      (Equiv.prodCongr (Equiv.refl _) i).trans (Fin.consEquiv (fun _ => e.idx n)),
      fun h => h.tens (hp h), fun g => ?_⟩
    ext ⟨j, k⟩ ⟨l, m⟩
    change (e.eval g).val j l * (f.eval g).val k m =
      tmat _ _ (Fin.cons j (i k)) (Fin.cons l (i m))
    simp [he, tmat_apply, Fin.prod_univ_succ]

variable (K) in
/-- Chevalley line stabilizer in a positive tensor expression. -/
theorem chevalley_line (G : Subgroup (GL n ℂ))
    (hz : ZClosed (SetLike.coe G)) (hd : DefinedOver K (SetLike.coe G)) :
    ∃ (e : TensorExpr) (v : e.idx n → ℂ), e.Positive ∧
      IsRationalPoint K v ∧ v ≠ 0 ∧
      ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v := by
  obtain ⟨e, S, he, hS, hG⟩ := chevalley_subspace K G hz hd
  obtain ⟨v, hr, hn, hw⟩ := hS.plucker_tensor _ rfl
  obtain ⟨f, i, hp, hf⟩ := e.exists_power n (Module.finrank ℂ S)
  refine ⟨f, v ∘ i, hp he, fun σ hσ => congrArg (· ∘ i) (hr σ hσ),
    fun h => hn (i.surjective.injective_comp_right h), fun g => ?_⟩
  rw [hG, hw, hf, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr (fun _ => i.surjective.injective_comp_right.eq_iff.symm)

end OAI.NumberTheory.Transcendence.Groups
