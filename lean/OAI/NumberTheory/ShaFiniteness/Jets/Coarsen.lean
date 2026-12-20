module
public import OAI.NumberTheory.ShaFiniteness.Jets.Rank
public import OAI.NumberTheory.ShaFiniteness.Jets.Padding
public import Mathlib.Analysis.Complex.Basic

/-!
## From local off-diagonal rank estimates to localization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Finset Matrix Classical

variable {ι : Type*} [Fintype ι] {d : ℕ} (src dst : ι → Grid d)
  (A : Matrix ι ι ℂ) {ε R τ r : ℝ}

def Clustered (ε R τ : ℝ) : Prop :=
  ∃ label : Grid d → Grid d, (∀ t : Grid d, dist t.val (label t).val ≤ R) ∧
    ∃ F : Matrix ι ι ℂ,
      (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (dst i) = label (src j) then 0 else A i j) - F i j‖ ≤ Real.exp (-τ)

lemma clustered_large (he : 0 ≤ ε) (hR : 1 ≤ R) : Clustered src dst A ε R τ := by
  refine ⟨fun _ => 0, fun t => ?_, 0, ?_, ?_⟩
  · simpa using (Pt.norm_le t.val).trans (by linarith : (1:ℝ)/2 ≤ R)
  · simpa using mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  · simp [(Real.exp_pos _).le]

lemma clustered_of_local (he : 0 < ε) (he' : ε < 1) (hR : 0 < R) (hR' : R ≤ 1)
    (hr : 0 < r) (hr' : 2*r ≤ buffer ε R)
    (hl : ∀ P : Pt, ∃ M : Matrix ι ι ℂ,
      (M.rank : ℝ) ≤ ε * r^2 / 8 * Fintype.card ι ∧
      ∀ i j, dist (dst i).val P ≤ r → buffer ε R / 2 ≤ dist (src j).val P →
        ‖A i j - M i j‖ ≤ Real.exp (-τ)) :
    Clustered src dst A ε R τ := by
  obtain ⟨l,s,hd,hs,hp⟩ := padding dst he he' hR hR'
  obtain ⟨n,_,f,hf,hn⟩ := grid_net hr (by money only [hr',he,he',hR,hR'])
  let row i := f (dst i).val
  let O i j := if l (dst i) = l (src j) then 0 else A i j
  have part (a : Grid n) : ∃ B : Matrix ι ι ℂ,
      (B.rank : ℝ) ≤ ε * r^2 / 8 * Fintype.card ι ∧
      ∀ i ∉ s, row i = a → ∀ j, ‖O i j - B i j‖ ≤ Real.exp (-τ) := by
    obtain ⟨M,hM,hm⟩ := hl a.val
    let p j := ∃ t : Grid d, dist t.val a.val ≤ r ∧ l t = l (src j)
    let D := diagonal (fun j => if p j then (0:ℂ) else 1)
    refine ⟨M*D, (Nat.cast_le.mpr (rank_mul_le_left ..)).trans hM, ?_⟩
    intro i hi ha j
    have hi' : dist (dst i).val a.val ≤ r := by rw [← ha]; exact hf _
    have iff : p j ↔ l (dst i) = l (src j) := by
      refine ⟨?_, fun h => ⟨_,hi',h⟩⟩
      rintro ⟨t,ht,ht'⟩
      exact (hp i hi t ((dist_triangle_right _ _ a.val).trans (by linarith))).trans ht'
    by_cases heq : l (dst i) = l (src j)
    · simp [O,heq,D,iff,(Real.exp_pos _).le]
    have far : buffer ε R < dist (dst i).val (src j).val :=
      lt_of_not_ge (mt (hp i hi _) heq)
    simpa [O,heq,D,iff] using hm i j hi'
      (by linarith [dist_triangle_right (dst i).val (src j).val a.val])
  choose B hB h using part
  let T := Matrix.of fun i j => B (row i) i j
  let F := Matrix.of fun i j => if i ∈ s then O i j else T i j
  refine ⟨l,hd,F,?_,?_⟩
  · have hb := sum_le_sum (s := univ) fun a _ => hB a
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum] at hb
    have hT := (Nat.cast_le.mpr (rank_rows row B)).trans hb
    have hT' : (T.rank : ℝ) ≤ ε / 2 * Fintype.card ι :=
      hT.trans (by money only [hn,hr,he])
    have hF := rank_same_rows F T s (fun i hi j => ite_eq_right hi)
    apply (Nat.cast_le.mpr hF).trans
    rw [Nat.cast_add]
    linarith
  · intro i j
    change ‖O i j - if i ∈ s then O i j else T i j‖ ≤ _
    split
    · simp [(Real.exp_pos _).le]
    · exact h _ i (by assumption) rfl j

end OAI.NumberTheory.ShaFiniteness.Jets
