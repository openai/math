module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Joint weight basis criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix

open Groups
variable {n : Type} [Fintype n] [DecidableEq n]

lemma defined_mw {N : Mat n} (h : IsRationalPoint ℚ N) (a : ℤ) :
    DefinedOver ℚ (mw N a : Set (n → ℂ)) := by
  have hp (j : ℕ) : IsRationalPoint ℚ (N ^ j) := by
    induction j with
    | zero => rw [pow_zero]; exact isRationalPoint_one
    | succ j ih => rw [pow_succ]; exact ih.mat_mul h
  unfold mw
  refine DefinedOver.sub_iSup fun j => DefinedOver.sub_iSup fun k => DefinedOver.sub_iSup fun _ => ?_
  exact (hp j).definedOver_range.sub_inf (hp (k+1)).definedOver_ker

lemma unit_cols {S : Mat n} (h : IsUnit S) (A : n → Set (n → ℂ))
    (hA : ∀ i, S.col i ∈ Submodule.span ℂ (A i)) :
    ∃ T : Mat n, IsUnit T ∧ ∀ i, T.col i ∈ A i := by
  let f := (Matrix.detRowAlternating (n := n) (R:=ℂ)).toMultilinearMap
  have hn : f S.col ≠ 0 := by
    change Sᵀ.det ≠ 0
    simpa using ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  by_contra! hx
  suffices ∀ s : Finset n, ∀ v : n → n → ℂ, (∀ i, if i ∈ s then v i ∈ Submodule.span ℂ (A i)
      else v i ∈ A i) → f v = 0 from hn (this Finset.univ S.col (by simpa))
  intro s
  induction s using Finset.induction with
  | empty =>
    intro v hv
    simp only [Finset.notMem_empty, ite_false] at hv
    by_contra he
    obtain ⟨i, hi⟩ := hx (Matrix.of v)ᵀ (by
      rw [Matrix.isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
      exact he)
    exact hi (hv i)
  | @insert i s hi ih =>
    intro v hv
    have e : Submodule.span ℂ (A i) ≤ LinearMap.ker (f.toLinearMap v i) := by
      rw [Submodule.span_le]
      intro x hx
      apply ih
      intro j
      by_cases g:j=i
      · simpa [g, hi]
      · simpa [g] using hv j
    simpa using LinearMap.mem_ker.mp (e (show v i ∈ _ by simpa using hv i))

namespace SplitMW

variable {N : Mat n} (J : SplitMW N)

lemma Y_coordinates (x : n → ℂ) (i : n) :
    (J.P⁻¹ *ᵥ J.Y *ᵥ x) i = J.w i * (J.P⁻¹ *ᵥ x) i := by
  rw [Y, mulVec_mulVec, ←mul_assoc, ←mul_assoc, nonsing_inv_mul _ J.det, one_mul,
    ←mulVec_mulVec, diagW, mulVec_diagonal]

def Homogeneous (x : n → ℂ) : Prop :=
  ∃ a : ℤ, ∀ i, (J.P⁻¹ *ᵥ x) i ≠ 0 → J.w i = a

lemma homogeneous_span {U : Submodule ℂ (n → ℂ)} (h : ∀ x ∈ U, J.Y *ᵥ x ∈ U) :
    U ≤ Submodule.span ℂ {x | x ∈ U ∧ J.Homogeneous x} := by
  suffices ∀ s : Finset n, ∀ x ∈ U, (∀ i ∉ s, (J.P⁻¹ *ᵥ x) i = 0) →
      x ∈ Submodule.span ℂ {x | x ∈ U ∧ J.Homogeneous x} from
    fun x hx => this Finset.univ x hx (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x hx hs
    by_cases he:J.Homogeneous x
    · exact Submodule.subset_span ⟨hx, he⟩
    unfold Homogeneous at he
    push Not at he
    obtain ⟨i, hi, _⟩ := he 0
    obtain ⟨j, hj, hne⟩ := he (J.w i)
    have hr (k) (hk : (J.P⁻¹ *ᵥ x) k ≠ 0) :
        J.Y *ᵥ x - (J.w k : ℂ) • x ∈ Submodule.span ℂ {x | x ∈ U ∧ J.Homogeneous x} := by
      refine ih (s.erase k) (Finset.erase_ssubset (not_not.mp (mt (hs k) hk))) _
        (sub_mem (h x hx) (U.smul_mem _ hx)) ?_
      intro l hl
      rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Y_coordinates, Pi.smul_apply, smul_eq_mul]
      by_cases hlk:l=k
      · rw [hlk, sub_self]
      · simp [hs l (by simpa [hlk] using hl)]
    have := sub_mem (hr i hi) (hr j hj)
    rw [sub_sub_sub_cancel_left, ← sub_smul] at this
    exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr (by exact_mod_cast hne))).mp this

lemma homogeneous_fits {S : Mat n} (hu : IsUnit S) (hs : ∀ i, J.Homogeneous (S.col i)) :
    ∃ w, FitsMW N S w := by
  obtain ⟨σ, hσ⟩ := perm_ne_zero ((Matrix.isUnit_nonsing_inv_iff.mpr J.unit).mul hu)
  refine ⟨fun i => J.w (σ i), fun i => J.compat.mpr (fun j hj => ?_),
    (Equiv.sum_comp σ J.w).trans J.sum⟩
  obtain ⟨_, ha⟩ := hs i
  by_contra h
  exact hj.ne ((ha (σ i) (hσ i)).trans (ha j h).symm)

end SplitMW

variable {ι : Type}

lemma joint_aux [LinearOrder ι] (N : ι → Mat n)
    (h : ∀ j, ∃ J : SplitMW (N j), ∀ k, j < k →
      J.Y * N k - N k * J.Y = (-2:ℂ) • N k)
    (s : Finset ι) :
    ∃ (S : Mat n) (w : ι → n → ℤ), IsUnit S ∧ ∀ j ∈ s, FitsMW (N j) S (w j) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨1, 0, isUnit_one, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨S, w, hu, hw⟩ := ih
    obtain ⟨J, hJ⟩ := h j
    let U i := ⨅ k ∈ s, mw (N k) (w k i)
    have hS (i) : S.col i ∈ U i := by
      simp only [U, Submodule.mem_iInf]
      exact fun k hk => (hw k hk).1 i
    have hU i : ∀ x ∈ U i, J.Y *ᵥ x ∈ U i := by
      simp only [U, Submodule.mem_iInf]
      exact fun x hx k hk => mw_stable (hJ k (hj k hk)) (hx k hk)
    obtain ⟨T, hT, hcol⟩ := unit_cols hu _ (fun i => J.homogeneous_span (hU i) (hS i))
    obtain ⟨v, hv⟩ := J.homogeneous_fits hT (fun i => (hcol i).2)
    refine ⟨T, fun k => if k=j then v else w k, hT, fun k hk => ?_⟩
    dsimp only
    split
    · subst k; exact hv
    · rename_i ne
      have hk := (Finset.mem_insert.mp hk).resolve_left ne
      refine ⟨fun i => ?_, (hw k hk).2⟩
      exact (iInf₂_le k hk : U i ≤ _) (hcol i).1

lemma joint_basis [LinearOrder ι] [Fintype ι] (N : ι → Mat n)
    (hN : ∀ j, IsRationalPoint ℚ (N j))
    (h : ∀ j, ∃ J : SplitMW (N j), ∀ k, j < k →
      J.Y * N k - N k * J.Y = (-2:ℂ) • N k) :
    ∃ (S : Mat n) (w : ι → n → ℤ),
      IsUnit S ∧ IsRationalPoint ℚ S ∧ ∀ j, FitsMW (N j) S (w j) := by
  obtain ⟨S, w, hu, hw⟩ := joint_aux N h Finset.univ
  simp only [Finset.mem_univ, true_implies] at hw
  let U i := ⨅ j, mw (N j) (w j i)
  have hU i : DefinedOver ℚ (U i : Set (n → ℂ)) :=
    DefinedOver.sub_iInf fun j => defined_mw (hN j) _
  have hS i : S.col i ∈ Submodule.span ℂ {x | x ∈ U i ∧ IsRationalPoint ℚ x} := by
    rw [(hU i).span_rat]
    unfold U; rw [ Submodule.mem_iInf]; exact fun j => (hw j).1 i
  obtain ⟨T, hT, hcol⟩ := unit_cols hu _ hS
  refine ⟨T, w, hT, ?_, fun j => ⟨fun i => (iInf_le _ j : U i ≤ _) (hcol i).1, (hw j).2⟩⟩
  exact isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_pi_iff.mp (hcol j).2 i

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
