module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Tensor
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-! Adjacent entries give Kummer subquotients, after Tate twist. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Matrix Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {p : TMatrix n} {q : TMatrix m}

omit [DecidableEq m] [Fintype m] in
lemma insertMatrix_transpose_apply (j : m ↪ n) (v : n → ℂ) (i : m) :
    ((insertMatrix j)ᵀ *ᵥ v) i = v (j i) := by
  simp [insertMatrix, mulVec, dotProduct, Matrix.one_apply]

omit [DecidableEq m] in
lemma insertMatrix_transpose_msurj (j : m ↪ n) :
    Function.Surjective (insertMatrix j)ᵀ.mulVec := by
  intro v
  exact ⟨insertMatrix j *ᵥ v, funext fun i =>
    (insertMatrix_transpose_apply ..).trans (insertMatrix_apply ..)⟩

lemma DHom.proj (j : m ↪ n) (hd : ∀ i, p.deg (j i) = q.deg i)
    (hp : ∀ i k, p.P (j i) (j k) = q.P i k)
    (hz : ∀ k ∉ Set.range j, ∀ i, p.P (j i) k = 0) :
    p.DHom q (insertMatrix j)ᵀ := by
  refine .of_col ?_ (fun k => ?_)
  · intro i k hi
    have h : k ≠ j i := by rintro rfl; rw [hd] at hi; omega
    simp [insertMatrix, h]
  · by_cases h : k ∈ Set.range j
    · obtain ⟨k,rfl⟩ := h
      exact (show (insertMatrix j)ᵀ *ᵥ p.P.val.col (j k) = q.P.val.col k
        from funext fun i => (insertMatrix_transpose_apply ..).trans (hp i k)) ▸ q.col_mem_bet k
    · rw [show (insertMatrix j)ᵀ *ᵥ p.P.val.col k = 0
        from funext fun i => (insertMatrix_transpose_apply ..).trans (hz k h i)]
      exact zero_mem _

def principal (p : TMatrix n) (j : m ↪ n) : TMatrix m :=
  ofMatrix (p.deg ∘ j) (p.P.val.submatrix j j) fun i k h => by
    rw [submatrix_apply, p.triangular _ _ h]
    simp

lemma adjacent_subquotient {i j : n} (hi : p.deg i = 1) (hj : p.deg j = 0) :
    (kummer (p.P i j)).Subquotient p.toSys := by
  let s := fun k => p.deg k > 0 ∨ k = j
  let e : Subtype s ↪ n := Function.Embedding.subtype _
  have he : (p.principal e).DHom p (insertMatrix e) := by
    refine .insert e (fun _ => rfl) (fun _ _ => rfl) (fun k hk l => ?_)
    have hk' : p.deg k ≤ 0 := not_lt.mp (fun h => hk ⟨⟨k, Or.inl h⟩,rfl⟩)
    have hl : 0 ≤ p.deg (e l) := l.prop.elim le_of_lt (fun h => (congrArg p.deg h |>.trans hj).ge)
    rw [p.triangular _ _ (le_trans hk' hl), ite_eq_right (fun h => hk ⟨l,h.symm⟩)]
  let a : Subtype s := ⟨i, .inl (by omega)⟩
  let b : Subtype s := ⟨j, .inr rfl⟩
  have hab : a ≠ b := fun h => (show i ≠ j by rintro rfl; omega) (congrArg e h)
  let u : Fin 2 ↪ Subtype s := ⟨![a,b], by
    intro k l h
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl⟩
  have ud (r) : p.deg (e (u r)) = ![1,0] r := by fin_cases r <;> assumption
  have hu : (p.principal e).DHom (step 0 (p.P i j)) (insertMatrix u)ᵀ := by
    refine .proj u ud ?_ ?_
    · intro r t
      rw [step_P]
      fin_cases r <;> fin_cases t
      · change p.P i i = tatePeriod ^ _
        rw [p.triangular _ _ le_rfl, ite_eq_left rfl, hi]
        simp
      · rfl
      · exact (p.triangular j i (by omega)).trans (ite_eq_right (by rintro rfl; omega))
      · change p.P j j = 1
        rw [p.triangular _ _ le_rfl, ite_eq_left rfl, hj, _root_.zpow_zero]
    · intro k hk r
      have hl : p.deg (e (u r)) ≤ 1 := by rw [ud]; fin_cases r <;> simp
      have hk' : p.deg (e k) > 0 :=
        k.prop.resolve_right (fun h => hk ⟨1,Subtype.ext h.symm⟩)
      exact (p.triangular _ _ (le_trans hl (show 1 ≤ p.deg (e k) by omega))).trans
        (ite_eq_right (fun h => hk ⟨r,e.injective h⟩))
  exact ⟨.of _, _, _, _, he.isHom, minj_toBet.mpr (insertMatrix_minj _),
    hu.isHom, msurj_toBet.mpr (insertMatrix_transpose_msurj _)⟩

lemma adjacent_kummer {P : RSys.Pred qbar HT}
    (hP : P.TensorClosed) (hp : P p.toSys) (ht : P hTate)
    {i j : n} (h : p.deg i - p.deg j = 1) :
    P (kummer (tatePeriod * p.unip i j)) := by
  let r := p.twist (-p.deg j)
  have hr : P r.toSys := by rw [twist_toSys]; exact hP.tateTwist hp ht _
  have hi : r.deg i = 1 := h
  have hj : r.deg j = 0 := add_neg_cancel _
  rw [← p.twist_unip (-p.deg j), unip_apply, hi, _root_.zpow_one, mul_div_cancel₀ _ tatePeriod_ne_zero]
  exact hP.subquotient hr (adjacent_subquotient hi hj)

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
