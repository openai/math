module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ArrayOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralCoordinates

/-!
# Literal operations on repetitions

and inclusion/projection. References as `Blend`, `Dabs`.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend

open Tablet OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix
open scoped Classical Kronecker

variable {I J : Type} [Fintype I] [Fintype J] {f : ValuationType} {L : ℝ}

lemma parts (T : I → Type) [∀ i, Fintype (T i)] (p : ∀ i, Tablet (T i)) (hl : 1 ≤ L) :
    Parts T p f L := by
  have out (i) : (sigma p).Literal (p i) (probe (Sigma.mk i)) f L := by
    apply Literal.cols
    intro j
    by_cases e : i = j
    · subst j; convert Literal.one (f := f) (p i) hl using 1
      ext; simp [probe_apply, one_apply]
    · convert Literal.zero (f := f) (L := L) (p j) (p i) using 1
      ext; simp [probe_apply,e]
  have inp (i) : (p i).Literal (sigma p) (probe (Sigma.mk i))ᵀ f L := by
    apply Literal.rows
    intro j
    by_cases e : i = j
    · subst j; convert Literal.one (f := f) (p i) hl using 1
      ext; simp [probe_apply, one_apply, eq_comm]
    · convert Literal.zero (f := f) (L := L) (p i) (p j) using 1
      ext; simp [probe_apply,e]
  exact ⟨out, inp, fun _ _ e => .rows (fun j => out (e j)),
    fun _ _ e => .cols (fun j => inp (e j))⟩

lemma duplications (hl : 1 ≤ L) : Duplications f L where
  project X Y _ _ _ _ p A ha P h e := by
    have id := Literal.one (f := f) p hl
    constructor
    · apply Literal.pre
      rw [Matrix.one_mul]
      apply Literal.pre
      rw [mul_fromCols, Matrix.mul_one]
      have left := id.post P h
      rw [Matrix.mul_one] at left
      exact left.sumCols (.pre (e.symm ▸ left))
    · apply Literal.pre
      rw [Matrix.one_mul]
      have k := (id.sumRows (Literal.zero _ (p.push A ha))).post _ (Surj.codiag (1 : Matrix X X ℂ))
      rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.one_mul, add_zero] at k
      simpa only [Matrix.mul_one] using! k.post P h
  spread X _ p I _ := by
    have id := Literal.one (f := f) p hl
    constructor
    · apply Literal.rows
      intro i
      convert id using 1
      ext; simp [spread, probe_apply, one_apply]
    · apply Literal.cols
      intro i
      convert id using 1
      ext; simp [spread, probe_apply, one_apply, eq_comm]

variable {X : Type} [Fintype X] [DecidableEq X]

lemma operator (A : Matrix J I ℂ) (h : f.On A L) (j i) : f.v (A j i) ≤ L := by
  cases f
  · exact (Matrix.norm_entry_le_l2_opNorm ..).trans (ValuationType.on_arch.mp h)
  · exact h.2 j i

lemma recipe (p : Tablet X) (A : Matrix J I ℂ)
    (h : ∀ j i, f.v (A j i) ≤ L) : Recipe p A f L := by
  let W : Matrix (copies J p).clay.Var (copies I p).clay.Var ℂ :=
    (mix p.clay.Var A).submatrix (Clay.sigmaE _) (Clay.sigmaE _)
  have g : (copies I p).Witness (copies J p) (mix X A) W f L :=
    .rows (fun j => .cols (fun i => Witness.scalar p _ (h j i)))
  refine ⟨g.literal, fun {_} => ⟨W,g.tint,g.pass,?_,?_⟩⟩
  · intro c hc v x hx
    have eq : mix X (c • A) = c • mix X A := by
      ext; exact mul_assoc ..
    rw [sol_scale, eq, smul_mulVec, inv_smul_smul₀ hc]
    exact g.pass hx
  · intro v j w
    rw [slot_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((A j i • 1 : Matrix p.clay.Var p.clay.Var ℂ)) *ᵥ _) w = _
    rw [smul_mulVec, one_mulVec]
    rfl

lemma inverse [DecidableEq J] (p : Tablet X) (A : Matrix J I ℂ) (B : Matrix I J ℂ)
    (ha : ∀ j i, f.v (A j i) ≤ L) (hb : ∀ i j, f.v (B i j) ≤ L) (hab : A * B = 1) :
    ∃ h : Surj (mix X A), Swap ((copies I p).push (mix X A) h) (copies J p) f L := by
  have e : mix X A * mix X B = 1 := by
    let r (K : Type) : Copies K X ≃ K × X := Equiv.sigmaEquivProd ..
    change (A ⊗ₖ (1 : Matrix X X ℂ)).submatrix (r J) (r I) *
      (B ⊗ₖ (1 : Matrix X X ℂ)).submatrix (r I) (r J) = _
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, hab, Matrix.mul_one,
      one_kronecker_one, submatrix_one _ (Equiv.injective _)]
  have h : Surj (mix X A) := fun z => ⟨mix X B *ᵥ z, by rw [mulVec_mulVec,e,one_mulVec]⟩
  refine ⟨h,.pre ?_,?_⟩
  · rw [Matrix.one_mul]
    exact (recipe p A ha).literal
  · rw [← e]
    exact (recipe p B hb).literal.post _ h

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend
