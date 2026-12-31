module

public import OAI.RepresentationTheory.Langlands.SCusp.ResidueMatrix.GradedMatrix

/-!
# Frames adapted to graded nilpotents and idempotents

Short column-exchange argument in place of graded kernels.
Minimizing a sum of costs of columns, we see
that a matrix element in frame coordinates can only be nonzero
if the cost of the image of the source column is at least
that of the target column.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

namespace ResidueMatrix

open Matrix Polynomial

variable {Γ k n : Type} [AddCommGroup Γ] [Field k] [Fintype n] [DecidableEq n]

/-- Conjugated matrix. -/
def inFrame (g : (Matrix n n k)ˣ) (Y : Matrix n n k) :=
  (g⁻¹).val * (Y * g.val)

lemma mul_frame (g : (Matrix n n k)ˣ) (Y) :
    g.val * inFrame g Y = Y * g.val := by
  rw [inFrame, ← mul_assoc, Units.mul_inv, one_mul]

variable {w : n → Γ} {a : Γ} {Y : Matrix n n k}

lemma Graded.frame {g} (h : Graded w a Y) (hg : Graded w 0 (g : (Matrix n n k)ˣ).val) :
    Graded w a (inFrame g Y) := by
  simpa [inFrame] using hg.inv.mul (h.mul hg)

lemma frame_col (g : (Matrix n n k)ˣ) (Y j) :
    (inFrame g Y).col j = (g⁻¹).val *ᵥ Y *ᵥ g.val.col j := rfl

lemma optimize (w : n → Γ) (f : (n → k) → ℕ) :
    ∃ g : (Matrix n n k)ˣ, Graded w 0 g.val ∧
      ∀ (a) (Y : Matrix n n k), Graded w a Y → ∀ i j, inFrame g Y i j ≠ 0 →
        f (g.val.col i) ≤ f (Y *ᵥ g.val.col j) := by
  classical
  let cost (A : Matrix n n k) := ∑ i, f (A.col i)
  have hex : ∃ c, ∃ g : (Matrix n n k)ˣ, Graded w 0 g.val ∧ cost g.val = c :=
    ⟨_,1,graded_one w,rfl⟩
  obtain ⟨g,hg,hc⟩ := Nat.find_spec hex
  refine ⟨g,hg,?_⟩
  intro a Y hY i j hij
  let v := Y *ᵥ g.val.col j
  let A := g.val.updateCol i v
  have ha : Graded w 0 A := by
    intro r s hne
    unfold A at hne
    by_cases hs : s = i
    · subst s
      rw [updateCol_self] at hne
      have h₁ := hY.frame hg i j hij
      have h₂ := hY.mul hg r j hne
      rw [add_zero, ← h₁, sub_left_inj] at h₂
      rw [h₂, sub_self]
    · rw [updateCol_ne hs] at hne
      exact hg _ _ hne
  have hu : IsUnit A := by
    let c := (inFrame g Y).col j
    have hv : v = fun k => ∑ s, c s • g.val k s := by
      have he : g.val *ᵥ c = v :=
        congrArg (fun B => B.col j) (mul_frame g Y)
      rw [← he]
      exact funext fun _ => Finset.sum_congr rfl fun _ _ => mul_comm ..
    unfold A
    rw [isUnit_iff_isUnit_det, hv, det_updateCol_sum, smul_eq_mul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr hij) ((isUnit_iff_isUnit_det _).mp g.isUnit)
  have hle : cost g.val ≤ cost A :=
    hc.trans_le (Nat.find_min' hex ⟨hu.unit, ha, rfl⟩)
  by_contra! hn
  refine hle.not_gt (Finset.sum_lt_sum (fun r _ => ?_) ⟨i,Finset.mem_univ _, ?_⟩)
  · by_cases hr : r=i
    · subst r
      rw [show A.col i = v from funext fun _ => updateCol_self]; exact hn.le
    · rw [show A.col r = g.val.col r from funext fun _ => updateCol_ne hr]
  · rwa [show A.col i = v from funext fun _ => updateCol_self]

lemma triangular_nil (h : Graded w a Y) (hn : ∃ m : ℕ, Y^m=0) :
    ∃ (g : (Matrix n n k)ˣ) (d : n → ℕ), Graded w 0 g.val ∧
      ∀ i j, inFrame g Y i j ≠ 0 → d i < d j := by
  classical
  have hex v : ∃ m : ℕ, Y^m *ᵥ v = 0 := by
    obtain ⟨m,hm⟩ := hn; exact ⟨m, by rw [hm,zero_mulVec]⟩
  let f v := Nat.find (hex v)
  obtain ⟨g,hg,hc⟩ := optimize w f
  refine ⟨g, fun i => f (g.val.col i), hg, fun i j hij =>
    lt_of_le_of_lt (hc _ _ h i j hij) ?_⟩
  have hv : Y ^ (f (g.val.col j)) *ᵥ g.val.col j = 0 := Nat.find_spec (hex _)
  dsimp only
  cases he : f (g.val.col j) with
  | zero =>
    rw [he, pow_zero, one_mulVec] at hv
    exact (hij (by
      change (inFrame g Y).col j i = 0
      rw [frame_col, hv, mulVec_zero, mulVec_zero]
      rfl)).elim
  | succ m =>
    rw [he, pow_succ, ← mulVec_mulVec] at hv
    exact Nat.lt_succ_of_le (Nat.find_min' (hex _) hv)

section

omit [AddCommGroup Γ]

lemma inFrame_zero (g : (Matrix n n k)ˣ) : inFrame g 0 = 0 := by simp [inFrame]
lemma inFrame_one (g : (Matrix n n k)ˣ) : inFrame g 1 = 1 := by simp [inFrame]

lemma inFrame_sub (g : (Matrix n n k)ˣ) (Y Z) :
    inFrame g (Y-Z) = inFrame g Y - inFrame g Z := by
  rw [inFrame, sub_mul, mul_sub]
  rfl

lemma inFrame_mul (g : (Matrix n n k)ˣ) (Y Z) :
    inFrame g (Y*Z) = inFrame g Y * inFrame g Z := by
  rw [inFrame, mul_assoc, ← mul_frame, ← mul_assoc Y, ← mul_assoc]
  rfl

lemma inFrame_inv (g : (Matrix n n k)ˣ) (Y) :
    inFrame (g⁻¹) (inFrame g Y) = Y := by
  rw [inFrame, inv_inv, ← mul_assoc, mul_frame, mul_assoc, Units.mul_inv, mul_one]

/-- First-block projector. -/
def proj (k : Type) [Field k] (b : n → Bool) : Matrix n n k :=
  diagonal fun i => if b i then 0 else 1

end

lemma diagonal_idem {E : Matrix n n k} (h : Graded w 0 E) (hi : E*E=E) :
    ∃ (g : (Matrix n n k)ˣ) (b : n → Bool), Graded w 0 g.val ∧
      inFrame g E = proj k b := by
  classical
  let f v := if E *ᵥ v = v ∨ E *ᵥ v = 0 then 0 else 1
  obtain ⟨g,hg,hc⟩ := optimize w f
  have hf j : f (g.val.col j) ≤ 0 := by
    by_cases hz : inFrame g E j j = 0
    · have hz' : inFrame g (1-E) j j ≠ 0 := by
        rw [inFrame_sub, inFrame_one, Matrix.sub_apply,hz]
        simp
      apply le_trans (hc _ _ ((graded_one _).sub h) j j hz')
      simp [f,mulVec_mulVec,mul_sub,hi]
    · apply le_trans (hc _ _ h j j hz)
      simp [f,mulVec_mulVec,hi]
  let b : n → Bool := fun j => decide (E *ᵥ g.val.col j = 0)
  refine ⟨g,b,hg,?_⟩
  have hm : E * g.val = g.val * proj k b := by
    ext i j : 1
    rw [proj, mul_diagonal]
    change (E *ᵥ g.val.col j) i = _
    by_cases hz : E *ᵥ g.val.col j = 0
    · simp [b,hz]
    · have he : E *ᵥ g.val.col j = g.val.col j := by simpa [f,hz] using hf j
      simp [b,hz]
      rw [he]
      rfl
  rw [inFrame,hm, ← mul_assoc,Units.inv_mul,one_mul]

end ResidueMatrix
end OAI.RepresentationTheory.Langlands.SCusp
