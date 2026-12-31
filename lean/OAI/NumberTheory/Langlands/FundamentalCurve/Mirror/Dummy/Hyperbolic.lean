module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Badge

/-! Hyperbolic sockets for phase dummies. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
namespace Dummy

open ED Code Torsion
open Matrix

abbrev D (d : Type) := d ⊕ d

variable {d : Type}

def x {R : Type} [AddCommGroup R] : (D d → R) →+ (d → R) where
  toFun p := p ∘ Sum.inl
  map_zero' := rfl
  map_add' _ _ := rfl

def v : (d → ℤ) →+ (D d → ℤ) where
  toFun p := Sum.elim p 0
  map_zero' := by funext i; cases i <;> rfl
  map_add' p q := by funext i; cases i <;> simp

variable [Fintype d] (T : Matrix d d ℤ)

def W : (d → P) →+ (D d → P) where
  toFun a := Sum.elim 0 (mp T *ᵥ a)
  map_zero' := by funext i; cases i <;> simp
  map_add' a b := by funext i; cases i <;> simp [mulVec_add]

@[simp] lemma x_W (a) : x (W T a) = 0 := rfl

lemma periods {l} (hl : Periods l) : Periods (W T l) := by
  rintro (i|i)
  · exact period_zero
  · exact hl.mulVec T i

variable [DecidableEq d]

omit [Fintype d] in
def H : Matrix (D d) (D d) ℤ := fromBlocks 0 1 1 0

omit [Fintype d] in
lemma symmetric : (H (d:=d)).IsSymm := by
  simp [H, Matrix.IsSymm, fromBlocks_transpose]


lemma swap (p : D d → P) : mp H *ᵥ p = Sum.elim (p ∘ Sum.inr) (x p) := by
  funext i; cases i <;>
    simp [H, x, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]

variable [Phases]

lemma parity_W (a) : parity H (W T a) = 1 := by
  simp [parity, deg, H, W, mulVec, dotProduct, Fintype.sum_sum_type]

variable [PhaseLaws]

lemma pairing_W (a p) : pairing p (mp H *ᵥ W T a) = pairing (x p) (mp T *ᵥ a) := by
  simp [swap, pairing, W, x, Fintype.prod_sum_type]

lemma deck_W (a p) (h : T.IsSymm) : deck H 0 (W T a) p = pairing a (mp T *ᵥ x p) := by
  rw [deck, parity_W, one_mul, add_zero, pairing_swap, pairing_mp_mulVec,
    (mp_symm symmetric).eq, pairing_W, ← pairing_swap, pairing_mp_mulVec, (mp_symm h).eq]

@[instance_reducible] def badge (d : Type) [Fintype d] [DecidableEq d] : Badge (d → ℤ) where
  d := D d
  B := H
  symm := symmetric
  v := v
  c := (gauge symmetric).choose
  ne := (gauge symmetric).choose_spec.1
  cocycle p _ := (gauge symmetric).choose_spec.2 p _

lemma q (p) : (badge d).q p = 0 := by
  simp [Badge.q, badge, H, v, deg, mulVec, dotProduct, Fintype.sum_sum_type]


lemma tw (p a) : (badge d).tw p (W T a) = twist T 0 p a := by
  change twist H 0 (v p) _ = _
  simp [twist, swap, W, v, dotProduct, Fintype.sum_sum_type]

lemma x_path (p q s) : x ((badge d).path p q s) = along p (x q) s := rfl

end Dummy

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
