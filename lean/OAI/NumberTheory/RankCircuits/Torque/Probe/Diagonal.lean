module

public import OAI.NumberTheory.RankCircuits.Spectral.Fourier

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectral.Shift
open Finset EC
open scoped Classical

variable {G L B K : Type*} [AddCommGroup G] (s : Shift G L B)

private def orbit : Setoid L where
  r i j := ∃ z, s.go z i = j
  iseqv := ⟨fun i => ⟨0,s.zero _⟩,
    by rintro _ _ ⟨z,rfl⟩; exact ⟨-z,s.undo ..⟩,
    by rintro _ _ _ ⟨z,rfl⟩ ⟨w,rfl⟩; exact ⟨w+z,s.add ..⟩⟩

private def root (i : L) := (Quotient.mk s.orbit i).out

private lemma reached (i : L) : ∃ z, s.go z (s.root i) = i :=
  Quotient.exact (Quotient.out_eq (Quotient.mk s.orbit i))

private def addr (i : L) := (s.reached i).choose

private lemma act (i : L) : s.go (s.addr i) (s.root i) = i :=
  (s.reached i).choose_spec

private lemma root_go (i : L) (z) : s.root (s.go z i) = s.root i :=
  congrArg Quotient.out ((Quotient.sound (s:=s.orbit) (a:=i) ⟨z,rfl⟩).symm)




private lemma fixed (i : L) : s.root (s.root i) = s.root i := by
  have h := s.root_go (s.root i) (s.addr i)
  rw [s.act] at h
  exact h.symm

variable [Field K] [DecidableEq L] (χ : Bichar G K)

private def rowFn (r : L) (p : G) (i : L) :=
  if r = s.root i then χ p (s.addr i) else 0

variable [Fintype G]

private def colFn (i r : L) (p : G) :=
  ∑ z, if i = s.go z r then χ z p else 0

private lemma col_go (i r : L) (p z : G) :
    s.colFn χ (s.go z i) r p = χ z p * s.colFn χ i r p := by
  unfold colFn
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun w => ?_)
  rw [Equiv.coe_addLeft,s.add,χ.add_left]
  simp only [s.eq z (s.go z i), s.undo]
  split <;> simp

private def active (q : L × G) :=
  s.root q.1 = q.1 ∧ s.colFn χ q.1 q.1 q.2 ≠ 0


private lemma col_origin {i r : L} {p} (h : s.colFn χ i r p ≠ 0) :
    s.color i = s.color r ∧ s.colFn χ r r p ≠ 0 := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hz
  · subst i
    exact ⟨s.inv ..,fun e => h (by rw [col_go,e,mul_zero])⟩
  · contradiction

private lemma inactive {r p} (h : ¬s.active χ (r,p)) (i j) :
    s.colFn χ i r p * s.rowFn χ r p j = 0 := by
  unfold rowFn
  split
  · subst r
    apply mul_eq_zero_of_left
    by_contra! u
    exact h ⟨s.fixed _,(s.col_origin χ u).2⟩
  · rw [mul_zero]

private abbrev Ix := {q // s.active χ q}
private def E (i : L) (q : s.Ix χ) := s.colFn χ i q.1.1 q.1.2
private def R (q : s.Ix χ) (i : L) := s.rowFn χ q.1.1 q.1.2 i

variable [Fintype L] {χ} (hp : χ.Perfect)
include hp

private lemma ER (i j : L) :
    ∑ q, s.E χ i q * s.R χ q j = if i = j then (Fintype.card G : K) else 0 := by
  calc
    _ = ∑ q : L × G, s.colFn χ i q.1 q.2 * s.rowFn χ q.1 q.2 j := by
      rw [← Fintype.sum_subtype_add_sum_subtype (s.active χ)]
      exact (add_eq_left.mpr (sum_eq_zero fun q _ => s.inactive χ q.2 ..)).symm
    _ = ∑ p, s.colFn χ i (s.root j) p * χ p (s.addr j) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [rowFn]
    _ = _ := by
      simp only [colFn, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      rw [sum_eq_single (s.addr j)]
      · rw [s.act]
        split <;> simp [hp.orthogonal]
      · intro z _ h
        split <;> simp [hp.orthogonal,h]
      · simp


omit [Fintype L] in
private lemma row_value {r p} (h : s.active χ (r,p)) (r' : L) (f : s.root r' = r') (z : G) :
    s.rowFn χ r p (s.go z r') = if r = r' then χ p z else 0 := by
  rw [rowFn,s.root_go,f]
  split
  · subst r'
    have t := s.act (s.go z r)
    rw [s.root_go,f] at t
    have d := s.col_go χ r r p (s.addr (s.go z r))
    rw [t,s.col_go] at d
    rw [hp.swap p z,hp.swap p (s.addr _),mul_right_cancel₀ h.2 d]
  · rfl

private lemma RE (q q' : s.Ix χ) :
    ∑ i, s.R χ q i * s.E χ i q' = if q = q' then (Fintype.card G : K) else 0 := by
  rcases q with ⟨⟨r,p⟩,h⟩
  rcases q' with ⟨⟨r',p'⟩,h'⟩
  simp only [R,E,colFn,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have f : s.root r' = r' := h'.1
  simp [s.row_value hp h r' f,hp.orthogonal,ite_and]


variable [CharZero K]

private lemma card_eq : Fintype.card L = Fintype.card (s.Ix χ) := by
  have t : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply Nat.cast_injective (R:=K)
  apply mul_right_cancel₀ t
  calc
    _ = ∑ i : L, ∑ q, s.E χ i q * s.R χ q i := by simp [s.ER hp]
    _ = ∑ q, ∑ i : L, s.R χ q i * s.E χ i q := by rw [sum_comm]; simp [mul_comm]
    _ = _ := by simp [s.RE hp]

private lemma mult (u : B × G → K) (i : L) (q : s.Ix χ) :
    ∑ j, s.mat χ u i j * s.E χ j q =
      s.E χ i q * u (s.color q.1.1,q.1.2) := by
  rcases q with ⟨⟨r,p⟩,_⟩
  change ∑ j, s.mat χ u i j * s.colFn χ j r p = s.colFn χ i r p * u (s.color r,p)
  rw [s.vec χ u (fun j => s.colFn χ j r p)]
  have w z : χ (-z) p = χ p z := by rw [χ.neg_left, hp.swap p z]
  simp only [s.col_go, w, ← mul_assoc, ← sum_mul]
  rw [kern_inv hp]
  by_cases h : s.colFn χ i r p = 0
  · rw [h,mul_zero,zero_mul]
  · rw [(s.col_origin χ h).1,mul_comm]


/-- Non-free-action square diagonalization; no control asserted on
the indexing by colors (index labels permuted freely). -/
public theorem diagonalize :
    ∃ d : L → B × G, ∃ M N : Matrix L L K,
      (∀ u, s.mat χ u * M = M * Matrix.diagonal (u ∘ d)) ∧
      M * N = (Fintype.card G : K) • (1 : Matrix L L K) ∧
      N * M = (Fintype.card G : K) • (1 : Matrix L L K) ∧
      ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v →
        ∀ i j, v (M i j) ≤ 1 ∧ v (N i j) ≤ 1 := by
  let e := Fintype.equivOfCardEq (s.card_eq hp)
  refine ⟨fun i => (s.color (e i).1.1,(e i).1.2),
    .of (fun i j => s.E χ i (e j)), .of (fun i j => s.R χ (e i) j), ?_, ?_, ?_, ?_⟩
  · intro u
    ext i j
    rw [Matrix.mul_diagonal]
    exact s.mult hp u i (e j)
  · ext i j
    rw [Matrix.mul_apply]
    have h := e.sum_comp (fun q => s.E χ i q * s.R χ q j)
    simp only [Matrix.of_apply,h, s.ER hp]
    simp [Matrix.one_apply]
  · ext i j
    simp [Matrix.mul_apply, s.RE hp, Matrix.one_apply]
  · intro v hv i j
    constructor
    · unfold Matrix.of E colFn
      change v (∑ z, _) ≤ _
      refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun z _ => ?_)
      split <;> simp [abs_chi]
    · rw [Matrix.of_apply, R, rowFn]
      split <;> simp [abs_chi]

end OAI.NumberTheory.RankCircuits.Spectral.Shift
