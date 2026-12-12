module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.MatrixAction
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Galois

/-!
# Permutations on a pair of registers

One "external" copy, one main. For each we take the full label
space repeated over L. All operations here are exact permutations,
so descend even over changing label sizes.

The strategy will be to obtain an blockDilation approximating the
ideal permutation
```
  external ← −external + main                 (feedback)
```
by realizing
```
  external ← external − u (vᵀ main)             (cable)
```
for a basis of integral v (and dual values u), finally reflecting.
Between cables we need to take short vacuous moves, for access to
new basis elements. Each step type interacts with Galois acting on
the main copy only. That action is pointwise on each L slice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Equiv

abbrev RegisterFamily (b : ℕ) (L W : Type) := L → ComplexDigits b W
abbrev RegisterPair (b : ℕ) (L W : Type) := RegisterFamily b L W × RegisterFamily b L W

variable {p : Pole} (n b : ℕ) (L : Type) {J ι : Type}

section
variable {X : Type}

/-- Repeat a permutation. -/
def replicated : Perm X →* Perm (L → X) :=
  MonoidHom.mk' (Equiv.arrowCongr (Equiv.refl L)) fun _ _ => rfl

theorem replicated_apply (e : Perm X) (x : L → X) (l) :
    replicated L e x l = e (x l) := rfl

/-- Permutation acting in the second component (of two like registers). -/
def innerPerm : Perm X →* Perm (X × X) :=
  MonoidHom.mk' (Equiv.prodCongr (Equiv.refl X)) fun _ _ => rfl

theorem innerPerm_apply (e : Perm X) (x : X × X) :
    innerPerm e x = (x.1, e x.2) := rfl

variable [AddGroup X]

def debit (f : X → X) : Perm (X × X) where
  toFun x := (x.1 - f x.2, x.2)
  invFun x := (x.1 + f x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem debit_apply (f : X → X) (x : X × X) :
    debit f x = (x.1 - f x.2, x.2) := rfl

theorem debit_zero : debit (0 : X → X) = 1 := by ext <;> simp [debit]

theorem debit_add (f g : X → X) : debit (f+g) = debit f * debit g := by
  ext <;> simp [debit, sub_eq_add_neg, add_assoc]

end

section
variable [Fintype J]

/-- Subtract M * main from external. -/
def pinch (M : Matrix J J ℤ) : Perm (RegisterPair b L J) :=
  debit (fun y l => ComplexDigits.iAct b M (y l))

theorem pinch_zero : pinch b L (0 : Matrix J J ℤ) = 1 := by
  simp only [pinch, ComplexDigits.iAct_zero]
  exact debit_zero

theorem pinch_add (M N : Matrix J J ℤ) :
    pinch b L (M + N) = pinch b L M * pinch b L N := by
  simp only [pinch, ComplexDigits.iAct_add, ← debit_add]
  rfl

theorem pinch_one [DecidableEq J] : pinch b L (1 : Matrix J J ℤ) = debit id := by
  simp only [pinch, ComplexDigits.iAct_one]
  rfl

/-- Rank-one cable on a single pair. -/
def cableBase (u v : J → ℤ) : Perm (ComplexDigits b J × ComplexDigits b J) :=
  debit (ComplexDigits.iAct b (vecMulVec u v))

/-- Cable: external ← external − u (vᵀ main). -/
def cable (u v : J → ℤ) : Perm (RegisterPair b L J) :=
  pinch b L (vecMulVec u v)

theorem cableBase_apply (u v : J → ℤ) (x : ComplexDigits b J × ComplexDigits b J) :
    cableBase b u v x = (x.1 - ComplexDigits.iAct b (vecMulVec u v) x.2, x.2) := rfl

theorem cable_slice (u v : J → ℤ) (x : RegisterPair b L J) (l) :
    ((cable b L u v x).1 l, (cable b L u v x).2 l) =
      cableBase b u v (x.1 l, x.2 l) := rfl

end

section
variable (J)

/-- External reflection. -/
def mirror : Perm (RegisterPair b L J) :=
  (Equiv.neg _).prodCongr (.refl _)

/-- Ideal feedback (involution, negates external and adds main). -/
def feedback : Perm (RegisterPair b L J) := mirror b L J * debit id

variable {b L J}

theorem mirror_apply (x : RegisterPair b L J) : mirror b L J x = (-x.1,x.2) := rfl

theorem feedback_apply (x : RegisterPair b L J) :
    feedback b L J x = (-x.1+x.2,x.2) := by
  simp [feedback, debit_apply, mirror_apply, sub_eq_add_neg, add_comm]

variable (b L J)

theorem feedback_sq : feedback b L J * feedback b L J = 1 :=
  Equiv.ext fun x => by simp [feedback_apply, add_comm, add_left_comm]

theorem mirror_innerPerm (e : Perm (RegisterFamily b L J)) :
    mirror b L J * innerPerm e = innerPerm e * mirror b L J := rfl

end

section
variable [Fintype ι] [DecidableEq ι]

/-- Permutation on one bus, associated to a Galois matrix. -/
def galBase (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) : Perm (ComplexDigits b (Ix n ι)) :=
  ComplexDigits.pDual b (gal n σ s s')

/-- Galois permutation (repeated). -/
def galPerm (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) : Perm (RegisterFamily b L (Ix n ι)) :=
  replicated L (galBase n b σ s s')

/-- Galois action, external trivial. -/
def galPair (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) : Perm (RegisterPair b L (Ix n ι)) :=
  innerPerm (galPerm n b L σ s s')

end

section

variable [Fintype J] [DecidableEq J]

theorem cable_dual
    (M : GL J ℤ_[2]) (u v : J → ℤ)
    (h : M.val *ᵥ (Int.castRingHom _ ∘ v) = Int.castRingHom _ ∘ v) :
    Commute (innerPerm (replicated L (ComplexDigits.pDual b M))) (cable b L u v) := by
  rw [Commute, SemiconjBy]
  apply Equiv.ext; intro x
  refine Prod.ext ?_ rfl
  change x.1 - _ = x.1 - _
  congr 1
  funext l
  change ComplexDigits.iAct b (vecMulVec u v) (x.2 l) =
    ComplexDigits.iAct b (vecMulVec u v) (ComplexDigits.pDual b M (x.2 l))
  have e : (vecMulVec u v).map (Int.castRingHom ℤ_[2]) =
      vecMulVec (Int.castRingHom _ ∘ u) (Int.castRingHom _ ∘ v) := by
    ext i j
    exact map_mul (Int.castRingHom ℤ_[2]) (u i) (v j)
  rw [ComplexDigits.pDual_apply, ← ComplexDigits.pAct_cast, ← ComplexDigits.pAct_mul, e, vecMulVec_mul,
    vecMul_transpose, show (M⁻¹).val *ᵥ (Int.castRingHom _ ∘ v) = _ from
      (by rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec])]

end

section
variable [Fintype ι] [DecidableEq ι]

theorem cable_galPair [Curves.ProGalois]
    {σ : Gal(ℂ/ℚ)} {s s' : Holonomy.Site p ι} {g}
    (h : Holonomy.Site.Rel σ s s') (v : s.Folds g) (v' : s'.Folds g)
    (u : Ix n ι → ℤ) :
    Commute (galPair n b L σ s s') (cable b L u (bettiTensor ℤ n g)) := by
  apply cable_dual
  rw [map_bettiTensor]
  exact v.gal_unit n v' h

/-- LoopFamily acting on target i only. -/
def hit (i : ι) (g : Loop p) : LoopFamily p ι :=
  Function.update 1 (i,true) g

omit [Fintype ι] in
theorem hit_apply (i : ι) (g : Loop p) (j) :
    hit i g j = if j = (i,true) then g else 1 := by
  by_cases h : j = (i,true) <;> simp [hit, h]

/-- Single-slice permutation when the dot at target i twists by g.
Labels forward (transpose rho on columns). -/
def hitBase (i : ι) (g : Loop p) : Perm (ComplexDigits b (Ix n ι)) :=
  (ComplexDigits.iDual b (rho n (hit i g)))⁻¹

theorem hitBase_apply (i : ι) (g : Loop p) (x) :
    hitBase n b i g x = ComplexDigits.iAct b (rho n (hit i g)).valᵀ x := rfl

/-- Full pair permutation on twisting target i by g. -/
def pairPerm (i : ι) (g : Loop p) : Perm (RegisterPair b L (Ix n ι)) :=
  innerPerm (replicated L (hitBase n b i g))

theorem feedback_galPair (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) (x) :
    ((galPair n b L σ s s')⁻¹ * feedback b L (Ix n ι) * galPair n b L σ s s') x =
      (-x.1 + galPerm n b L σ s s' x.2, x.2) := by
  rw [galPair, ← map_inv, Perm.mul_apply, Perm.mul_apply, feedback_apply]
  rw [innerPerm_apply, innerPerm_apply]
  simp

end

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
