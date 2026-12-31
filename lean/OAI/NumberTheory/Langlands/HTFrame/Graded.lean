module

public import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Weight multiplicities via traces of diagonal projections
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame


variable {ι κ μ : Type} {k : Type} [Field k]

/-- Matrix preserves weights (row weights `v`, column weights `w`). -/
def Graded (v : ι → ℤ) (w : κ → ℤ) (A : Matrix ι κ k) : Prop :=
  ∀ i j, v i ≠ w j → A i j = 0

variable [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

def proj (w : ι → ℤ) (n : ℤ) : Matrix ι ι k :=
  Matrix.diagonal (fun i => if n = w i then 1 else 0)

lemma trace_proj (w : ι → ℤ) (n : ℤ) :
    ((Finset.univ.val.map w).count n : k) = (proj w n).trace := by
  rw [proj, Matrix.trace_diagonal]
  rw [Multiset.count_map, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

variable {u : ι → ℤ} {v : κ → ℤ} {w : μ → ℤ}
  {A : Matrix κ ι k} {B : Matrix μ κ k}

lemma Graded.comm (h : Graded v u A) (n : ℤ) : proj v n * A = A * proj u n := by
  ext i j
  simp only [proj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases e : v i = u j
  · rw [e, mul_comm]
  · rw [h i j e, mul_zero, zero_mul]

variable [CharZero k]

lemma Graded.weights (h : Graded v u A)
    (C : Matrix ι κ k) (hAC : A * C = 1) (hCA : C * A = 1) :
    Finset.univ.val.map v = Finset.univ.val.map u := by
  ext n
  apply Nat.cast_injective (R := k)
  rw [trace_proj, trace_proj]
  calc
    _ = (proj v n * (A*C)).trace := by rw [hAC, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, h.comm, Matrix.trace_mul_cycle, hCA, Matrix.one_mul]

/-- Split identities used for traces; we don't need to impose `B * A = 0`. -/
def TraceSplit (A : Matrix κ ι k) (B : Matrix μ κ k) : Prop :=
  ∃ (C : Matrix ι κ k) (D : Matrix κ μ k), C * A = 1 ∧ B * D = 1 ∧ A * C + D * B = 1

lemma TraceSplit.weights (s : TraceSplit A B) (ha : Graded v u A) (hb : Graded w v B) :
    Finset.univ.val.map v = Finset.univ.val.map u + Finset.univ.val.map w := by
  obtain ⟨C, D, hca, hbd, h⟩ := s
  ext n
  rw [Multiset.count_add]
  apply Nat.cast_injective (R := k)
  rw [trace_proj, Nat.cast_add, trace_proj, trace_proj]
  calc
    _ = (proj v n * (A * C + D * B)).trace := by rw [h, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ha.comm,
        Matrix.trace_mul_cycle, hca, Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
        ← hb.comm, Matrix.mul_assoc, hbd, Matrix.mul_one]

omit [CharZero k]

lemma TraceSplit.map (s : TraceSplit A B) {l : Type} [Field l] (f : k →+* l) :
    TraceSplit (A.map f) (B.map f) := by
  obtain ⟨C, D, hca, hbd, h⟩ := s
  refine ⟨C.map f, D.map f, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hca, Matrix.map_one] <;> simp
  · rw [← Matrix.map_mul, hbd, Matrix.map_one] <;> simp
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add, h, Matrix.map_one] <;> simp

/-- Express a matrix in new frames `X`, `Y`. -/
def changeFrame (X : (Matrix ι ι k)ˣ) (Y : (Matrix κ κ k)ˣ) (A : Matrix κ ι k) :
    Matrix κ ι k := (Y⁻¹).val * A * X.val

variable (X : (Matrix ι ι k)ˣ) (Y : (Matrix κ κ k)ˣ) (Z : (Matrix μ μ k)ˣ)

lemma mul_changeFrame : Y.val * changeFrame X Y A = A * X.val := by
  rw [changeFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

lemma changeFrame_mul :
    changeFrame Y Z B * changeFrame X Y A = changeFrame X Z (B * A) := by
  rw [changeFrame, Matrix.mul_assoc, mul_changeFrame, changeFrame]
  simp only [Matrix.mul_assoc]

lemma changeFrame_add (C : Matrix κ ι k) :
    changeFrame X Y A + changeFrame X Y C = changeFrame X Y (A + C) := by
  simp only [changeFrame, Matrix.mul_add, Matrix.add_mul]

lemma changeFrame_one : changeFrame X X 1 = 1 := by
  rw [changeFrame, Matrix.mul_one, Units.inv_mul]

lemma TraceSplit.change (s : TraceSplit A B) :
    TraceSplit (changeFrame X Y A) (changeFrame Y Z B) := by
  obtain ⟨C, D, hca, hbd, h⟩ := s
  refine ⟨changeFrame Y X C, changeFrame Z Y D, ?_, ?_, ?_⟩
  · rw [changeFrame_mul, hca, changeFrame_one]
  · rw [changeFrame_mul, hbd, changeFrame_one]
  · rw [changeFrame_mul, changeFrame_mul, changeFrame_add, h, changeFrame_one]

omit [Fintype ι] [DecidableEq ι] in
lemma unit_rect_cancel (A A' : Matrix κ ι k) (h : Y.val * A = Y.val * A') : A = A' := by
  have e := congrArg (fun B => (Y⁻¹).val * B) h
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using e

lemma changeFrame_intertwine (f : k →+* k)
    {S P : Matrix ι ι k} {T Q : Matrix κ κ k}
    (hX : S * X.val.map f = X.val * P)
    (hY : T * Y.val.map f = Y.val * Q)
    (h : A * S = T * A) (hfix : A.map f = A) :
    Q * (changeFrame X Y A).map f = changeFrame X Y A * P := by
  apply unit_rect_cancel Y
  rw [← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, ← Matrix.map_mul, mul_changeFrame,
    Matrix.map_mul, hfix, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hX,
    ← Matrix.mul_assoc Y.val, mul_changeFrame, Matrix.mul_assoc]



open FRep Module

variable {G : Type*} [Group G] {U V W : FRep k G}
  (a : Basis ι k U) (b : Basis κ k V) (c : Basis μ k W)

lemma traceSplit_of_shortExact {i : U.Hom V} {p : V.Hom W} (h : ShortExact i p) :
    TraceSplit (LinearMap.toMatrix a b i.toLinearMap)
      (LinearMap.toMatrix b c p.toLinearMap) := by
  obtain ⟨r, s, hr, hs, hrs⟩ := h.exists_linear_splitting
  refine ⟨LinearMap.toMatrix b a r, LinearMap.toMatrix c b s, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, hr, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, hs, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, ← map_add,
      hrs, LinearMap.toMatrix_id]

lemma intertwine_hom (f : U.Hom V) (g : G) :
    LinearMap.toMatrix a b f.toLinearMap * U.toMatrix a g =
      V.toMatrix b g * LinearMap.toMatrix a b f.toLinearMap := by
  rw [toMatrix_apply, toMatrix_apply, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp, f.2 g]

end OAI.NumberTheory.Langlands.HTFrame
