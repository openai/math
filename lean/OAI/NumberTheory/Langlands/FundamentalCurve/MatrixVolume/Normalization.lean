module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Projection

/-! Normalization at identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


private lemma falling_self (r : ℕ) : falling r r = r.factorial := by
  suffices h : ∀ k ≤ r, falling r k = r.descFactorial k by simpa [Nat.descFactorial_self] using h r le_rfl
  intro k hk
  induction k with
  | zero => simp [falling]
  | succ k ih =>
      have hkr := Nat.le_of_succ_le hk
      rw [falling_succ,ih hkr,Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkr,mul_comm]

lemma Herm.repeated (hd : Herm A D) (r : ℕ) : Herm A (repeated r D) := hd.submatrix _

private def splitProd (i : ι) (r : ℕ) :
    (Without i × Fin r) ⊕ Fin r ≃ ι × Fin r :=
  Equiv.ofBijective (Sum.elim (fun j => (j.1.val,j.2)) (Prod.mk i)) (by
    constructor
    · rintro (⟨j,s⟩|s) (⟨k,t⟩|t) h
      · simp only [Sum.elim_inl, Prod.mk.injEq] at h
        rw [Subtype.ext h.1, h.2]
      · exact (j.property (congrArg Prod.fst h)).elim
      · exact (k.property (congrArg Prod.fst h.symm)).elim
      · exact congrArg _ (congrArg Prod.snd h)
    · rintro ⟨j,t⟩
      by_cases he : j = i
      · subst j; exact ⟨.inr t,rfl⟩
      · exact ⟨.inl (⟨j,he⟩,t),rfl⟩)

set_option backward.isDefEq.respectTransparency.types false in
lemma Laws.normalization [Fintype ι] [DecidableEq ι] (L : Laws A a V)
    {r : ℕ} (ha : a = r) :
    V.v (repeated r (1 : Sq n ι)) = (r.factorial : ℝ) ^ Fintype.card ι := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    cases isEmpty_or_nonempty ι
    · rw [L.empty,← h,Fintype.card_eq_zero,pow_zero]
    obtain ⟨i⟩ := ‹Nonempty ι›
    let D := repeated r (1 : Sq n (Without i))
    have hd : Herm A D := Herm.one.repeated _
    have dp : PSD D := Pos.one.psd.submatrix _
    have he :
        (repeated r (1 : Sq n ι)).submatrix (splitProd i r) (splitProd i r) =
          stack D 1 r 1 := by
      ext (⟨j,s⟩|s) (⟨l,t⟩|t) : 1
      · simp [repeated,splitProd,D,stack,attach,one_apply,Subtype.val_inj]
      · simp [repeated,splitProd,stack,attach,one_apply,j.property]
      · simp [repeated,splitProd,stack,attach,one_apply,Ne.symm l.property]
      · simp [repeated,splitProd,stack,attach]
    have hc : Fintype.card (Without i) + 1 = k := by
      simpa [h] using Fintype.card_congr (splitProd i 1)
    have hD : V.v D = _ := ih _ (by omega) (ι := Without i) rfl
    rw [← L.perm (splitProd i r) (Herm.one.repeated _), he,
      L.stack_volume hd dp A.one_mem (star_one ..) (one_mul _) r 1 one_pos,
      theta_one L.n_pos, mul_one, ha, falling_self, hD, ← hc, pow_succ']
    simp

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
