module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Interference
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Effect of an impulse on low prices

We may translate in a spectator or in a common thermal direction:
prices can only drop. For the gate changing the hidden port read, use
the interference inequality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN Fwd Physics

variable {S : Static} {A B D E : Alphabet} {C : Climate S}

namespace Climate.Valid

variable (h : C.Valid) (X : Screen S)

include h in
theorem adjoin_bell (p : Port A D) (B : Alphabet) (t : ℝ) :
    X.adjoin (C.bell X p t) (C.thermal B t) = C.bell X (p.prod (.refl B)) t := by
  rw [h.bell_lr, Port.left_prod, Port.right_prod, bell_trans, bell_trans, bell, bell,
    tag_refl]
  rfl

variable {W : Type} [Finite W] [CommRing W] {υ : Type} [Fintype υ]
variable (p : Port (GroupLab W υ) A)

private theorem repr (C : Climate S) (X : Screen S)
    (y : X.Flag A) (z : State C.G (WordLab W)) (s : υ → W) :
    price C p .low X y z s =
      -pairing (X.adjoin y (gas W C z)) (C.bell X (wire p .low s) (temp W)) +
        X.rank * plain W C .low z := by rw [Score2.pairing_eq]; rfl


include h

theorem price_apart (y : X.Flag A) (z : State C.G (WordLab W))
    (s : υ → W) {q : Port B A} (a : p.Apart q) (t : ℝ) :
    price C p .low X (y + C.bell X q t) z s ≤ price C p .low X y z s := by
  rw [repr, repr, Screen.adjoin_add_left, ← bell_trans]
  refine add_le_add (neg_le_neg ?_) le_rfl
  apply le_trans _ (X.pairing_add_ge ..)
  have b : (q.trans (.left _ _)).Apart (wire p .low s) := by
    intro x v w
    simp only [Port.put_trans, Port.get_left, Port.put_left, put_wire_low, a.get]
  rw [h.pairing_bell_apart X b, add_zero]

theorem price_warm [Nontrivial W] (y : X.Flag A) (z : State C.G (WordLab W))
    (s : υ → W) (t : ℝ) :
    price C p .low X (y + C.bell X p (t * temp W)) (warm z t) s ≤ price C p .low X y z s := by
  rw [repr, repr, h.gas_warm, Screen.adjoin_add, h.adjoin_bell, h.plain_low_warm]
  have tr := wire_trans (.refl _) p .low s
  rw [Port.refl_trans] at tr
  apply le_trans (add_le_add (neg_le_neg (X.pairing_add_ge ..)) le_rfl)
  rw [tr]
  have e : temp W * (t * temp W) * Real.log (Nat.card (WordLab W)) = t := by
    rw [mul_left_comm, mul_assoc, ← sq, show Nat.card (WordLab W) = Nat.card W from rfl, temp_sq_mul, mul_one]
  rw [pairing_comm (C.bell X _ (t * temp W)), h.pairing_bell_trans, e]
  exact le_of_eq (by ring)

theorem tug_price (y : X.Flag A) (x z : State C.G (WordLab W))
    (r s : υ → W) :
    price C (keeps p) .low X (X.run (tug p r).port (X.adjoin y (gas W C x))) z s =
      Interference.bill C p X y x z s (-(s ⬝ᵥ r)) := by
  let u := ((tug p r).symm.port.prod (.refl (WordLab W))).trans
    (Lab.Gate.assoc A (WordLab W) (WordLab W)).port
  rw [repr, ← X.pairing_run u]
  have get (a : A.prod (Interference.aux W)) :
      ((wire (keeps p) .low s).trans u).get a =
        (Interference.ear p s (-(s ⬝ᵥ r))).get a := by
    rw [Interference.get_ear]
    change a.2.2 + s ⬝ᵥ p.get (p.put a.1 (p.get a.1 - a.2.1 • r)) = _
    rw [p.get_put, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hot : C.bell X ((wire (keeps p) .low s).trans u) (temp W) =
      C.bell X (Interference.ear p s (-(s ⬝ᵥ r))) (temp W) :=
    h.bell_hot X (temp_nonneg _) (fun a b ↦ by rw [get, get])
  rw [← bell_trans, hot]
  unfold u
  rw [Rack.run_trans, Screen.run_prod_adjoin, ← Rack.run_trans, Port.port_trans_symm,
    Rack.run_refl, Rack.run_refl, Screen.assoc_adjoin, ← h.gas_tens]
  rfl

theorem strike_price [Nontrivial W] (y : X.Flag A) (x z : State C.G (WordLab W))
    (r s : υ → W) (R Δ : ℝ) :
    price C (keeps p) .low X (strike C p X y x r R Δ) (warm z Δ) s ≤
      price C p .low X y z s + X.rank * shearFee C (-(s ⬝ᵥ r)) x z := by
  have a : (keeps p).Apart (.right _ _) := (Port.apart _ _).pre_left _
  unfold strike
  rw [← bell, ← bell, ← bell]
  apply le_trans (h.price_warm ..)
  apply le_trans (h.price_apart X _ _ _ _ a _)
  apply le_trans (h.price_apart X _ _ _ _ a _)
  rw [h.tug_price]
  exact Interference.bill_le p X y x z h _ _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
