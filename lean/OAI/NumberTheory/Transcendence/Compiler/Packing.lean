module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs

/-!
# Packing many gates

A direct sum of gates (along the state wire) and a tensor product
of gates (e.g., multiple slots for the F argument). Used to transport
the compiler criteria and arithmetic hypotheses.

`warp` is the common operation of acting in the state variables only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MatrixApprox
open scoped Kronecker

variable {K X B W : Type}

/-! ## State warps -/

section Warp
variable {A C A' C' : Type} [Fintype A] [Fintype C] [Semiring K]

/-- Multiply on left and right on the state wire only. -/
def warp (L : Matrix C' C K) (R : Matrix A A' K)
    (T : Matrix (C × B) (A × W) K) :
    Matrix (C' × B) (A' × W) K :=
  Matrix.of fun cb aw =>
    ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1

variable (L : Matrix C' C K) (R : Matrix A A' K)
  (T : Matrix (C × B) (A × W) K)

theorem warp_apply (cb aw) :
    warp L R T cb aw =
      ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1 := rfl

theorem warp_eq_kron [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W] :
    warp L R T =
      (L ⊗ₖ (1 : Matrix B B K)) * T * (R ⊗ₖ (1 : Matrix W W K)) := by
  ext ⟨c,b⟩ ⟨a,w⟩
  rw [Matrix.mul_assoc]
  simp [warp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Finset.mul_sum, mul_assoc]

theorem map_warp {K' : Type} [Semiring K'] (f : K →+* K') :
    (warp L R T).map f = warp (L.map f) (R.map f) (T.map f) := by
  ext
  simp [warp_apply]

/-- Memory-fixed block. -/
def cut (b : B) (w : W) {U V : Type}
    (T : Matrix (U × B) (V × W) K) : Matrix U V K :=
  T.submatrix (fun i => (i,b)) (fun j => (j,w))

theorem cut_warp (b : B) (w : W) :
    cut b w (warp L R T) = L * cut b w T * R := by
  ext
  rw [Matrix.mul_assoc]
  simp only [cut, Matrix.submatrix_apply, warp_apply, Matrix.mul_apply, Finset.mul_sum,
    mul_assoc]

omit [Semiring K] [Fintype A] [Fintype C] in
theorem eq_of_cut_eq {T U : Matrix (C × B) (A × W) K}
    (h : ∀ b w, cut b w T = cut b w U) : T = U := by
  ext ⟨i,b⟩ ⟨j,w⟩
  exact congrFun (congrFun (h b w) i) j

theorem warp_one [DecidableEq A] [DecidableEq C] :
    warp 1 1 T = T :=
  eq_of_cut_eq (by simp [cut_warp])

theorem warp_warp {A'' C'' : Type} [Fintype A'] [Fintype C']
    (L' : Matrix C'' C' K) (R' : Matrix A' A'' K) :
    warp L' R' (warp L R T) = warp (L' * L) (R * R') T :=
  eq_of_cut_eq (by simp only [cut_warp, Matrix.mul_assoc, implies_true])

theorem warp_pick [DecidableEq A] [DecidableEq C]
    (f : C' → C) (g : A' → A) :
    warp (Matrix.of fun i j => if f i = j then 1 else 0)
      (Matrix.of fun i j => if i = g j then 1 else 0) T =
      T.submatrix (Prod.map f id) (Prod.map g id) := by
  ext cb aw
  simp [warp_apply, ite_mul, mul_ite, Prod.map]

end Warp

/-! ## Stacking -/

section Stack
variable {A C : Type}

def stackEquiv (X C B : Type) : (X × C) × B ≃ (C × B) × X :=
  (Equiv.prodAssoc ..).trans (Equiv.prodComm ..)

variable [DecidableEq X]

/-- Stack along the state indices. -/
def stack [Zero K] (T : X → Matrix (C × B) (A × W) K) :
    Matrix ((X × C) × B) ((X × A) × W) K :=
  (Matrix.blockDiagonal T).submatrix (stackEquiv ..) (stackEquiv ..)

theorem stack_apply [Zero K] (T : X → Matrix (C × B) (A × W) K)
    (cb aw) :
    stack T cb aw = if cb.1.1 = aw.1.1 then
      T cb.1.1 (cb.1.2, cb.2) (aw.1.2, aw.2) else 0 :=
  Matrix.blockDiagonal_apply T _ _

theorem map_stack {K' : Type} [Zero K] [Zero K'] (f : K → K') (hf : f 0 = 0)
    (T : X → Matrix (C × B) (A × W) K) :
    (stack T).map f = stack (fun x => (T x).map f) := by
  ext cb aw
  simp only [Matrix.map_apply, stack_apply]
  split
  · rfl
  · exact hf

/-- Stack just one wire. -/
def stackWire [Zero K] (L : X → Matrix C A K) : Matrix (X × C) (X × A) K :=
  (Matrix.blockDiagonal L).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem stackWire_apply [Zero K] (L : X → Matrix C A K) (xc ya) :
    stackWire L xc ya = if xc.1 = ya.1 then L xc.1 xc.2 ya.2 else 0 :=
  Matrix.blockDiagonal_apply L _ _

theorem cut_stack [Zero K] (b : B) (w : W) (T : X → Matrix (C × B) (A × W) K) :
    cut b w (stack T) = stackWire (fun x => cut b w (T x)) := by
  ext xc ya
  simp only [cut, Matrix.submatrix_apply, stack_apply, stackWire_apply]

variable [Semiring K] [Fintype X] {A' C' : Type}

theorem stackWire_mul [Fintype C] (L : X → Matrix C' C K) (D : X → Matrix C A K) :
    stackWire (fun x => L x * D x) = stackWire L * stackWire D := by
  simp only [stackWire, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem stack_mul {U : Type} [Fintype C] [Fintype B]
    (L : X → Matrix (C' × U) (C × B) K) (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => L x * T x) = stack L * stack T := by
  simp only [stack, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem stack_warp [Fintype C] [Fintype A]
    (L : X → Matrix C' C K) (R : X → Matrix A A' K)
    (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => warp (L x) (R x) (T x)) =
      warp (stackWire L) (stackWire R) (stack T) :=
  eq_of_cut_eq (by simp only [cut_stack, cut_warp, stackWire_mul, implies_true])

end Stack

/-! ## Tensor products on slots -/

section Slots
variable {S : Type} [Fintype S] {A C M N : S → Type}

/-- Tensor product, organizing all states before all memories. -/
def parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((∀ i, C i) × (∀ i, N i)) ((∀ i, A i) × (∀ i, M i)) K :=
  (piKronecker T).submatrix (Equiv.arrowProdEquivProdArrow ..).symm
    (Equiv.arrowProdEquivProdArrow ..).symm

theorem parallel_apply [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (cb aw) :
    parallel T cb aw = ∏ i, T i (cb.1 i, cb.2 i) (aw.1 i, aw.2 i) := rfl

theorem cut_parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (b : ∀ i, N i) (w : ∀ i, M i) :
    cut b w (parallel T) = piKronecker (fun i => cut (b i) (w i) (T i)) := rfl

variable [DecidableEq X]

/-- Stack many parallel gates with common port formats. -/
def mount [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((X × (∀ i, C i)) × (∀ i, N i))
      ((X × (∀ i, A i)) × (∀ i, M i)) K :=
  stack (fun x => parallel (T x))

theorem mount_apply [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) (cb aw) :
    mount T cb aw = if cb.1.1 = aw.1.1 then
      ∏ i, T cb.1.1 i (cb.1.2 i, cb.2 i) (aw.1.2 i, aw.2 i) else 0 :=
  stack_apply _ _ _

theorem map_mount {K' : Type} [CommSemiring K] [CommSemiring K'] (f : K →+* K')
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    (mount T).map f = mount (fun x i => (T x i).map f) := by
  ext cb aw
  simp [mount_apply, apply_ite f]

end Slots

end OAI.NumberTheory.Transcendence.Compiler
