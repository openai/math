module

public import OAI.NumberTheory.Langlands.Tensor.LegMap
public import OAI.NumberTheory.Langlands.Tensor.Tariff.Op

/-! # Matrix notation and charges -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {α β γ δ ι K : Type}

section

variable [CommSemiring K]

/-- Matrix action (types need no chosen enumeration). -/
def onVec (M : Matrix β α K) (t : α → K) (b : β) : K := ∑ᶠ a, M b a * t a

theorem onVec_eq [Fintype α] (M : Matrix β α K) (t : α → K) :
    onVec M t = M.mulVec t :=
  funext fun _ => finsum_eq_sum_of_fintype _

theorem onVec_mul [Finite α] [Fintype β]
    (N : Matrix γ β K) (M : Matrix β α K) (t : α → K) :
    onVec (N * M) t = onVec N (onVec M t) := by
  let := Fintype.ofFinite α
  simp only [onVec_eq, Matrix.mulVec_mulVec]

@[simp] theorem onVec_one [Finite α] [DecidableEq α] (t : α → K) :
    onVec (1 : Matrix α α K) t = t := by
  let := Fintype.ofFinite α
  simp [onVec_eq]

/-- Tensor product of two matrices. -/
def outerM (M : Matrix β α K) (N : Matrix δ γ K) : Matrix (β × δ) (α × γ) K :=
  .of fun b a => M b.1 a.1 * N b.2 a.2

@[simp] theorem outerM_apply (M : Matrix β α K) (N : Matrix δ γ K) (b a) :
    outerM M N b a = M b.1 a.1 * N b.2 a.2 := rfl

section

variable {α β γ : ι → Type}

/-- Tensor product of a family of matrices. -/
def piM (M : ∀ i, Matrix (β i) (α i) K) : Matrix (∀ i, β i) (∀ i, α i) K :=
  .of fun b a => ∏ᶠ i, M i (b i) (a i)

@[simp] theorem piM_apply (M : ∀ i, Matrix (β i) (α i) K) (b a) :
    piM M b a = ∏ᶠ i, M i (b i) (a i) := rfl

theorem onVec_piM (M : ∀ i, Matrix (β i) (α i) K) (t) :
    onVec (piM M) t = legMap M t := rfl

theorem piM_mul [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
    (N : ∀ i, Matrix (γ i) (β i) K) (M : ∀ i, Matrix (β i) (α i) K) :
    piM (fun i => N i * M i) = piM N * piM M := by
  ext b a
  simp only [piM_apply, Matrix.mul_apply, finprod_eq_prod_of_fintype,
    Fintype.prod_sum, Finset.prod_mul_distrib]

theorem legMap_mul [Finite ι] [∀ i, Finite (α i)] [∀ i, Fintype (β i)]
    (N : ∀ i, Matrix (γ i) (β i) K) (M : ∀ i, Matrix (β i) (α i) K)
    (t) :
    legMap (fun i => N i * M i) t = legMap N (legMap M t) := by
  classical
  let := Fintype.ofFinite ι
  rw [← onVec_piM, piM_mul, onVec_mul, onVec_piM, onVec_piM]

end
end

variable [Field K]

theorem act_apply (M : Matrix β α K) (t : α × γ → K) (b) :
    act M t b = onVec M (fun a => t (a,b.2)) b.1 := rfl

theorem act_mul [Finite α] [Fintype β] (N : Matrix γ β K)
    (M : Matrix β α K) (t : α × δ → K) :
    act (N * M) t = act N (act M t) := by
  funext b
  simp only [act_apply, onVec_mul]

@[simp] theorem act_one [Finite α] [DecidableEq α] (t : α × γ → K) :
    act (1 : Matrix α α K) t = t :=
  funext fun b => by rw [act_apply, onVec_one]

theorem onVec_outer_one [Finite α] [DecidableEq γ] [Finite γ]
    (M : Matrix β α K) (t : α × γ → K) :
    onVec (outerM M (1 : Matrix γ γ K)) t = act M t := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite γ
  funext b
  simp [onVec, act, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Matrix.one_apply]

namespace Tariff

variable (τ : Tariff K) [Finite α] [Finite β]

theorem vec_onVec (M : Matrix β α K) (t) :
    τ.vec (onVec M t) ≤ τ.op M + τ.vec t :=
  τ.vec_action ..

theorem op_mul [Finite γ] {ρ : Type} [Fintype ρ] (N : Matrix γ ρ K) (M : Matrix ρ α K) :
    τ.op (N*M) ≤ τ.op N + τ.op M := by
  apply τ.op_le_iff.mpr
  intro t
  change τ.vec (onVec _ t) ≤ _
  rw [onVec_mul, add_assoc]
  exact (τ.vec_onVec ..).trans <| add_le_add_right (τ.vec_onVec ..) _

theorem op_one [DecidableEq α] : τ.op (1 : Matrix α α K) ≤ 0 :=
  τ.op_le_iff.mpr fun t => by
    change τ.vec (onVec _ t) ≤ _
    rw [onVec_one, zero_add]

theorem vec_slices' (t : α × β → K) :
    τ.vec t = soft τ.side (fun b => τ.vec (fun a => t (a,b))) := by
  trans τ.vec (fun p : β × α => t p.swap)
  · exact τ.vec_equiv (Equiv.prodComm ..) (fun _ => rfl)
  rw [vec_slices]
  rfl

theorem vec_act [Finite γ] (M : Matrix β α K) (t : α × γ → K) :
    τ.vec (act M t) ≤ τ.op M + τ.vec t := by
  rw [vec_slices', τ.vec_slices' t, ← soft_const_add]
  exact soft_mono fun c => τ.vec_onVec M (fun a => t (a,c))

theorem op_outer_one [Finite γ] [DecidableEq γ] (M : Matrix β α K) :
    τ.op (outerM M (1 : Matrix γ γ K)) ≤ τ.op M := by
  apply τ.op_le_iff.mpr
  intro t
  change τ.vec (onVec _ t) ≤ _
  rw [onVec_outer_one]
  exact τ.vec_act ..

end Tariff

/-- Price ignoring all formats (giving every vector the vector charge). -/
def vectorPrice {X : Type} (τ : Tariff K) : Price X K :=
  Test.lift (fun _ t => τ.vec t) (fun f h => τ.vec_pad f h.injective h.coeff h.zero)

@[simp] theorem vectorPrice_eval {X} [Finite α] (τ : Tariff K)
    (A : Format X α) (t) :
    (vectorPrice τ).eval A t = τ.vec t :=
  Test.lift_mk ..

theorem vectorPrice_matrixLaw {X} (τ : Tariff K) :
    (vectorPrice (X := X) τ).MatrixLaw τ := by
  constructor
  intro α β _ _ x M γ _ C t
  rw [vectorPrice_eval, vectorPrice_eval, add_comm]
  exact τ.vec_act ..

end OAI.NumberTheory.Langlands.Tensor
