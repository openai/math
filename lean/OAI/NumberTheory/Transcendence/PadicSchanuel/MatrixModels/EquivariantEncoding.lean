module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutations
public import OAI.NumberTheory.RadixEnumeration
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Equivariant encoding by cyclic addresses

Partition the address interval into blocks indexed by the radix enumeration. Within each
block, the modular general linear group acts contravariantly on the encoded labels, and
the coordinate functions satisfy exact equivariance.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (RadixEnumeration)

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology

abbrev lampSize (b : ℕ) (I : Type) := 2 ^ (b * (2 * Nat.card I))

/-- A lamp ledger: tiling according to a tariff. Coordinates (slots
doubled) indexed by I ⊕ I. -/
structure Ledger (L b : ℕ) (I : Type) [Fintype I] where
  tariff : RadixEnumeration (L ^ depth L b) (I ⊕ I)
  count : ℕ
  sizes : Fin count → ℕ
  blocks (i) : tariff.Block (sizes i)
  sum : ∑ i, sizes i = lampSize b I

namespace Ledger

variable {L b : ℕ} {I : Type}

def coords : Label L b I ≃+ (I ⊕ I → R L b) where
  toFun x := Sum.elim (fun i ↦ (x i).1) (fun i ↦ (x i).2)
  invFun y i := (y (.inl i), y (.inr i))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl

variable [Fintype I] (d : Ledger L b I)

def price (x : Label L b I) : ℕ :=
  d.tariff.price (coords x)

def bill (x : Label L b I) : Lamp b I := d.price x

lemma safe (i : Fin d.count) {x} (h : d.price x < d.sizes i)
    (M : Matrix I I (R L b)) : d.price (labelMap M x) < d.sizes i := by
  obtain ⟨r, hr⟩ := (d.blocks i).2
  rw [price, hr, ← map_nsmul, EmbeddingLike.map_eq_zero_iff] at h ⊢
  rw [← map_nsmul, h, map_zero]

abbrev Loc := Σ i : Fin d.count, Fin (d.sizes i)

def start (i : Fin d.count) : Lamp b I :=
  ↑(∑ j : Fin i.val, d.sizes (Fin.castLE i.isLt.le j))

def number : d.Loc ≃ Lamp b I :=
  (finSigmaFinEquiv.trans (finCongr d.sum)).trans
    { toFun := fun i ↦ i.val
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x ↦ x.natCast_zmod_val }

lemma number_eq (p : d.Loc) : d.number p = d.start p.1 + p.2.val := by
  change ((finSigmaFinEquiv p).val : Lamp b I) = _
  rw [finSigmaFinEquiv_apply, Nat.cast_add, start]

def tag (y : Lamp b I) : Fin d.count :=
  (d.number.symm y).1

lemma exists_code (y : Lamp b I) : ∃ x, d.price x = (d.number.symm y).2.val := by
  obtain ⟨v, -, h⟩ := d.tariff.bij.surjOn
    ((d.number.symm y).2.isLt.trans_le (d.blocks _).1)
  exact ⟨coords.symm v, by rw [price, AddEquiv.apply_symm_apply, h]⟩

def code (y : Lamp b I) : Label L b I := (d.exists_code y).choose

lemma price_code (y : Lamp b I) : d.price (d.code y) = (d.number.symm y).2.val :=
  (d.exists_code y).choose_spec

lemma balance (y : Lamp b I) : d.start (d.tag y) + d.bill (d.code y) = y := by
  rw [bill, d.price_code, tag, ← d.number_eq, Equiv.apply_symm_apply]

lemma unique {y z} (ht : d.tag y = d.tag z) (hx : d.code y = d.code z) : y = z :=
  (d.balance y).symm.trans (by rw [ht, hx, d.balance])

def turn (M : Matrix I I (R L b)) (y : Lamp b I) : Lamp b I :=
  d.number ⟨d.tag y, ⟨_, d.safe (d.tag y)
    (x := d.code y) (by rw [d.price_code]; exact Fin.isLt _) M⟩⟩

lemma tag_turn (M) (y) : d.tag (d.turn M y) = d.tag y := by
  rw [turn, tag, Equiv.symm_apply_apply]

lemma code_turn (M) (y) : d.code (d.turn M y) = labelMap M (d.code y) := by
  apply coords.injective
  apply d.tariff.injective
  rw [← price, d.price_code, turn, Equiv.symm_apply_apply]
  rfl

lemma turn_mul (M N : Matrix I I (R L b)) (y) :
    d.turn (M*N) y = d.turn N (d.turn M y) :=
  d.unique (by rw [d.tag_turn, d.tag_turn, d.tag_turn])
    (by rw [d.code_turn, d.code_turn, d.code_turn, labelMap_mul])

variable [DecidableEq I]

lemma turn_one (y) : d.turn 1 y = y :=
  d.unique (d.tag_turn 1 y) (by rw [d.code_turn, labelMap_one])

/-- Lamp representation. -/
def rotor : GL I (R L b) →* Equiv.Perm (Lamp b I) where
  toFun g :=
    { toFun := d.turn g⁻¹.val
      invFun := d.turn g.val
      left_inv := fun y ↦ by rw [← d.turn_mul, Units.inv_mul, d.turn_one]
      right_inv := fun y ↦ by rw [← d.turn_mul, Units.mul_inv, d.turn_one] }
  map_one' := Equiv.ext d.turn_one
  map_mul' g h := Equiv.ext fun y ↦ by
    change d.turn (g*h)⁻¹.val y = _
    rw [_root_.mul_inv_rev, Units.val_mul, d.turn_mul]; rfl

def share (j : I) (p : Fin d.count) : Lamp b I :=
  if j = Classical.choice (show Nonempty I from ⟨j⟩) then d.start p else 0

lemma sum_share (p : Fin d.count) : ∑ j, d.share j p = d.start p := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    have : Subsingleton (Lamp b I) := by
      rw [Lamp, Nat.card_of_isEmpty, mul_zero, mul_zero, Bits, pow_zero]
      infer_instance
    exact Subsingleton.elim ..
  | inr h =>
    change (∑ j, if j = Classical.choice h then d.start p else 0) = _
    simp

def payment (j : I) (v : Wire L b I) (y : Lamp b I) : Lamp b I :=
  d.share j (d.tag y) + d.bill (labelMap (vecMulVec v (Pi.single j 1)) (d.code y))

lemma twist (j) (v) (g : GL I (R L b)) (y) :
    d.payment j v (d.rotor g y) = d.payment j (g⁻¹.val *ᵥ v) y := by
  change d.payment j v (d.turn g⁻¹.val y) = _
  rw [payment, payment, tag_turn, code_turn, ← labelMap_mul, mul_vecMulVec]

private lemma diag_col (j : I) (x : Label L b I) (k : I) :
    labelMap (vecMulVec (Pi.single j 1) (Pi.single j 1)) x k =
      if k = j then x k else 0 := by
  rw [labelMap_apply]
  by_cases h : k = j
  · subst k; simp [vecMulVec, Pi.single_apply]
  · simp [vecMulVec, h]

private lemma sum_price (x : Label L b I) :
    ∑ j, d.price (labelMap (vecMulVec (Pi.single j 1) (Pi.single j 1)) x) = d.price x := by
  have coord (i : I ⊕ I) (j : I) :
      coords (labelMap (vecMulVec (Pi.single j 1) (Pi.single j 1)) x) i =
      if Sum.elim id id i = j then coords x i else 0 := by
    rcases i with k | k
    · change (labelMap _ x k).1 = if k = j then (x k).1 else 0
      rw [diag_col]
      split <;> rfl
    · change (labelMap _ x k).2 = if k = j then (x k).2 else 0
      rw [diag_col]
      split <;> rfl
  simp only [price, d.tariff.price_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [coord, apply_ite (d.tariff.fee i), d.tariff.zero_fee]

lemma total (y : Lamp b I) :
    ∑ j, d.payment j (Pi.single j 1) y = y := by
  unfold payment bill
  rw [Finset.sum_add_distrib, sum_share, ← Nat.cast_sum, d.sum_price]
  exact d.balance y

variable (e : ComplexDigits b I ≃ Lamp b I)

def device : MatrixPermutationModel L I b where
  lamp := e
  fly := e.symm.permCongrHom.toMonoidHom.comp d.rotor
  pay j v x := d.payment j v (e x)

lemma correct : (d.device e).Correct where
  total x := d.total (e x)
  twist j v g x := by
    change d.payment j v (e (e.symm (d.rotor g (e x)))) = _
    rw [e.apply_symm_apply, d.twist]; rfl

end Ledger
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
