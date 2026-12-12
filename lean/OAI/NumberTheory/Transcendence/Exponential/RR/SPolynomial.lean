module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SArithmetic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Conjugation by a polynomial model

For expressing the instruction family in the finite-place supplement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR

open Matrix MatrixApprox MvPolynomial Arith S
open Real (exp log)
open scoped Kronecker

variable {K : Subfield qbar} {V W U ι : Type} {P a b p : ℝ} {d d' L : ℕ}

namespace PolySize

variable {A : Matrix V W (MvPolynomial ι qbar)} {B : Matrix W U (MvPolynomial ι qbar)}

lemma mono (h : PolySize K d a A) (hd : d ≤ d') (hab : a ≤ b) :
    PolySize K d' b A :=
  ⟨h.over, h.size.mono hab, fun i j => (h.degree i j).trans hd⟩

lemma fee [Finite V] [Finite W] (h : PolySize K d a A) :
    ∃ f, Fee f a ∧ ∀ v i j e, v.abv ((A i j).coeff e) ≤ exp (f v) := by
  obtain ⟨f,hf,hx⟩ := Fee.of_sized h.size (by
    apply (Set.finite_iUnion (fun i => Set.finite_iUnion (fun j =>
      finiteRange_mvCoeff (A i j)))).subset
    rintro _ ⟨⟨i,j,e⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,⟨e,rfl⟩⟩⟩)
  exact ⟨f,hf, fun v i j e => hx v (i,j,e)⟩

private lemma mem (h : PolySize K d a A) (i j) :
    A i j ∈ coeffsSubring ι K.toSubring :=
  h.over i j

lemma mul [Finite ι] [Finite V] [Fintype W] [Finite U]
    (h : PolySize K d a A) (h' : PolySize K d' b B) (hW : Charge W p) :
    PolySize K (d+d') (p + (Nat.card ι * (d:ℝ) + (a+b))) (A * B) := by
  refine ⟨fun i j => ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_apply]
    change _ ∈ coeffsSubring ι K.toSubring
    exact sum_mem (fun _ _ => mul_mem (h.mem _ _) (h'.mem _ _))
  · obtain ⟨f,hf,hx⟩ := h.fee
    obtain ⟨g,hg,hy⟩ := h'.fee
    apply ((Fee.arch hW.nonneg).add ((Fee.arch (by positivity)).add (hf.add hg))).sized
    rintro v ⟨i,j,e⟩
    dsimp only
    rw [Matrix.mul_apply, coeff_sum]
    exact v.abv_sum_le_of_card (by simpa using hW.card) (fun k _ =>
      v.abv_mvCoeff_mul_le (card_support_exp (Nat.cast_le.mpr (h.degree i k)))
        (hx v i k) (hy v k j) _)
  · rw [Matrix.mul_apply]
    exact (totalDegree_finsetSum ..).trans (Finset.sup_le (fun k _ =>
      (totalDegree_mul ..).trans (add_le_add (h.degree i k) (h'.degree k j))))

lemma of_cash {M : Matrix V W qbar} (h : Cash K a M) :
    PolySize K 0 a (M.map (C (σ := ι))) := by
  refine ⟨fun i j => ?_, ?_, fun i j => by simp⟩
  · change _ ∈ coeffsSubring ι K.toSubring
    exact C_mem_coeffsSubring.mpr (h.mem i j)
  · classical
    obtain ⟨f,hf,hx⟩ := h.bill
    apply hf.sized
    rintro v ⟨i,j,e⟩
    simp only [map_apply, coeff_C]
    split
    · exact hx ..
    · rw [map_zero]; positivity

lemma restrict [Finite V] [Finite W] (h : PolySize K d a A) {X Y : Type}
    {M : Matrix X Y (MvPolynomial ι qbar)}
    (hr : ∀ i j, M i j = 0 ∨ ∃ x y, M i j = A x y) :
    PolySize K d a M := by
  refine ⟨fun i j e => ?_, ?_, fun i j => ?_⟩
  · rcases hr i j with e | ⟨x,y,e⟩
    · simp [e]
    · rw [e]; exact h.over ..
  · obtain ⟨f,hf,hx⟩ := h.fee
    apply hf.sized
    rintro v ⟨i,j,e⟩
    dsimp only
    rcases hr i j with he | ⟨x,y,he⟩
    · rw [he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]
      positivity
    · rw [he]; exact hx ..
  · rcases hr i j with e | ⟨x,y,e⟩
    · simp [e]
    · rw [e]; exact h.degree ..

lemma wide [Finite V] [Finite W] (h : PolySize K d a A) (U : Type) [DecidableEq U] :
    PolySize K d a (A ⊗ₖ (1 : Matrix U U _)) := by
  apply h.restrict
  rintro ⟨i,u⟩ ⟨j,u'⟩
  by_cases e : u = u'
  · right; exact ⟨i,j,by simp [e]⟩
  · left; simp [one_apply,e]

lemma eval [Finite ι] (h : PolySize K d a A) (σ : qbar →+* ℂ)
    (hb : 0 ≤ b) {x : ι → ℂ} (hx : ∀ i, ‖x i‖ ≤ exp b) :
    MatSmall (Nat.card ι * (d:ℝ) + a + d*b) (A.map (eval₂Hom σ x)) := by
  intro i j
  change ‖eval₂ σ x (A i j)‖ ≤ _
  rw [← eval_map]
  have hd : (((MvPolynomial.map σ) (A i j)).totalDegree : ℝ) ≤ d := by
    rw [totalDegree_map_of_injective σ.injective]
    exact Nat.cast_le.mpr (h.degree i j)
  apply (norm_eval_le_pow (Real.one_le_exp hb) hx _).trans
  rw [norm_eq_sum, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hb))
    (by positivity) (by positivity)
  apply (Finset.sum_le_card_nsmul _ _ (exp a) (fun e _ => by
    rw [coeff_map_apply]
    exact h.size.complex σ (i,j,e))).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_support_exp hd) (by positivity)

end PolySize

namespace Model

variable [Fintype V] {M : Model V ι}

/-- Convert a gate to a polynomial family using a transport model. -/
def exportGate (M : Model V ι) (I : Gate V L qbar) : Gate V L (MvPolynomial ι qbar) :=
  (M.fwd ⊗ₖ 1) * I.map C * (M.bwd ⊗ₖ 1)

lemma Represents.exportGate {k : Type*} [CommRing k] {σ : qbar →+* k}
    {x : ι → k} {T : Coord V V k} (h : M.Represents σ x T) (I : Gate V L qbar) :
    (M.exportGate I).map (eval₂Hom σ x) =
      (wide T _).change (wide T _) (I.map σ) := by
  have aux (A : Matrix V V (MvPolynomial ι qbar)) :
      (A ⊗ₖ (1 : Matrix (Fin L) (Fin L) _)).map (eval₂Hom σ x) = A.map (eval₂Hom σ x) ⊗ₖ 1 := by
    ext i j
    by_cases e : i.2 = j.2 <;> simp [one_apply,e]
  rw [Model.exportGate, Matrix.map_mul, Matrix.map_mul, aux, aux, h.1, h.2,
    Coord.change, wide_mat, wide_inv]
  rw [show (I.map C).map (eval₂Hom σ x) = I.map σ by ext; simp]

variable [Fintype ι]

omit [Fintype V] in
private lemma Light.term_cost (h : M.Light K P d) (hP : 1 ≤ P) :
    Nat.card ι * (d:ℝ) ≤ P := by
  rw [Nat.card_eq_fintype_card]
  exact (mul_le_mul h.card h.degree (by positivity) (by positivity)).trans
    (Real.mul_self_sqrt (by linarith)).le

lemma Light.exportGate (h : M.Light K P d) (hP : 1 ≤ P) (hV : Charge V P)
    {I : Gate V L qbar} (hI : Cash K a I) :
    PolySize K (2*d) (6*P + 2*L + a) (M.exportGate I) := by
  have hVL := hV.product (Charge.fin (n := L) le_rfl)
  apply (((h.fwd.wide (Fin L)).mul (.of_cash hI) hVL).mul (h.bwd.wide (Fin L)) hVL).mono
  · omega
  rw [add_zero d]
  linarith [h.term_cost hP, Real.sqrt_le_left (show 0 ≤ P by linarith) |>.mpr
    (show P ≤ P^2 by nlinarith)]

lemma Light.small (h : M.Light K P d) (hP : 1 ≤ P)
    {σ : qbar →+* ℂ} {x : ι → ℂ} (hx : ∀ i, ‖x i‖ ≤ exp (√P))
    {T : Coord V V ℂ} (hT : M.Represents σ x T) : T.Small (3*P) := by
  have hle : Nat.card ι * (d:ℝ) + √P + d*√P ≤ 3*P := by
    nlinarith [h.term_cost hP, h.degree, Real.sqrt_nonneg P, Real.sq_sqrt (show 0 ≤ P by linarith)]
  rw [Coord.Small, ← hT.1, ← hT.2]
  exact ⟨(h.fwd.eval σ (by positivity) hx).mono hle,
    (h.bwd.eval σ (by positivity) hx).mono hle⟩

end Model

/-- Regroup two changes of coordinates in the sensitivity conclusion. -/
lemma sensitive_change [Fintype V] [Fintype W] [DecidableEq W] [Fintype U]
    (P R : ℝ) (c : ℕ) (Q : ℝ)
    (I : Gate V L ℂ) (C : Coord (W × U) V ℂ) (T : Coord V V ℂ) (τ : ℝ) :
    Sensitive P R c Q ((wide T _).change (wide T _) I) C τ ↔
      Sensitive P R c Q I (C.comp T) τ := by
  simp_rw [Sensitive, ← wide_mat, ← wide_inv, ← Coord.change.eq_1, ← Coord.comp_change, wide_comp]

end OAI.NumberTheory.Transcendence.Exponential.RR
