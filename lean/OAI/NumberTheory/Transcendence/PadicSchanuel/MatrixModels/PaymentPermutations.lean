module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixTransport

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open Equiv LimitState
open scoped Alphabet

variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]

section

variable {b : ℕ}

variable (L) in
/-- Lamp number subtraction. -/
def charge (q : ComplexDigits b I → Lamp b I) : Perm (ComplexDigits b I × ComplexDigits b I) where
  toFun p := ((lampNumber L).symm (lampNumber L p.1 - q p.2), p.2)
  invFun p := ((lampNumber L).symm (lampNumber L p.1 + q p.2), p.2)
  left_inv _ := by simp
  right_inv _ := by simp

def cable (j : I) (v : Wire L b I) : Perm (ComplexDigits b I × ComplexDigits b I) :=
  charge L (pay j v)

lemma cable_apply (j : I) (v : Wire L b I) (p : ComplexDigits b I × ComplexDigits b I) :
    cable j v p =
      ((lampNumber L).symm (lampNumber L p.1 - pay j v p.2), p.2) :=
  rfl

lemma cable_eq_charge (j : I) (v : Wire L b I) :
    cable j v = charge L (pay j v) :=
  rfl

section
variable [Fact L.Prime] [HasMatrixPermutationModels]

lemma cable_fly (j : I) (v : Wire L b I) (g : GL I (R L b)) :
    cable j v * (Equiv.refl _).prodCongr (fly g) =
      (Equiv.refl _).prodCongr (fly g) * cable j (g⁻¹.val *ᵥ v) := by
  apply Equiv.ext
  intro p
  simp [cable_apply, pay_fly]

lemma fly_cable (j : I) (v : Wire L b I) (g : GL I (R L b)) :
    (Equiv.refl _).prodCongr (fly g) * cable j v =
      cable j (g.val *ᵥ v) * (Equiv.refl _).prodCongr (fly g) := by
  rw [cable_fly, mulVec_mulVec, Units.inv_mul, one_mulVec]

end

variable (L)

lemma charge_apply (q : ComplexDigits b I → Lamp b I) (p : ComplexDigits b I × ComplexDigits b I) :
    charge L q p =
      ((lampNumber L).symm (lampNumber L p.1 - q p.2), p.2) :=
  rfl

lemma charge_add (q r : ComplexDigits b I → Lamp b I) :
    charge L (q + r) = charge L q * charge L r := by
  apply Equiv.ext
  intro p
  simp [charge_apply, sub_eq_add_neg, add_assoc]

lemma charge_zero : charge L (0 : ComplexDigits b I → Lamp b I) = 1 := by
  apply Equiv.ext
  intro p
  simp [charge_apply]

/-- External reflection. -/
def reflect : Perm (ComplexDigits b I) :=
  (lampNumber L).trans ((Equiv.neg _).trans (lampNumber L).symm)

lemma reflect_apply (x : ComplexDigits b I) :
    reflect L x = (lampNumber L).symm (-lampNumber L x) :=
  rfl

lemma kick_apply (q : ComplexDigits b I → Lamp b I) (p : ComplexDigits b I × ComplexDigits b I) :
    ((reflect L).prodCongr (Equiv.refl _) * charge L q : Perm (ComplexDigits b I × ComplexDigits b I)) p =
      ((lampNumber L).symm (q p.2 - lampNumber L p.1), p.2) := by
  simp [reflect_apply, charge_apply]

lemma kick_sq (q : ComplexDigits b I → Lamp b I) :
    ((reflect L).prodCongr (Equiv.refl _) * charge L q) ^ 2 = 1 := by
  rw [sq]
  apply Equiv.ext
  intro p
  rw [Perm.mul_apply, kick_apply, kick_apply]
  simp

end

namespace CompatibleRadixScale

variable {ι : Type} {b : ι → ℕ} {s : Scale ι} {B : ScaledFamily ι}
variable [Fact L.Prime] [HasMatrixPermutationModels]

lemma near_cable (w : CompatibleRadixScale s b) (j : I) (v : ∀ i, Wire L (b i) I) :
    s.Near (fun i p ↦ cable j (v i) p)
      (fun i p ↦ (p.1 - approximateAction (vecMulVec (v i) (Pi.single j 1)) p.2, p.2)) :=
  (w.near_lamp_sub_pay j v).pair (.refl _)

lemma qiso_cable (w : CompatibleRadixScale s b) (j : I) (v : ∀ i, Wire L (b i) I) :
    s.QuasiAdditiveEquiv (fun i ↦ cable j (v i)) :=
  (w.near_cable j v).symm.quasi
    ((Scale.QuasiAdditive.fst.sub ((w.quasi_approximateAction _).comp .snd)).pair .snd)

variable (L I) in
lemma qiso_reflect (w : CompatibleRadixScale s b) :
    s.QuasiAdditiveEquiv (fun i ↦ (reflect L : Perm (ComplexDigits (b i) I))) :=
  (w.near_lamp_neg L I).symm.quasi Scale.QuasiAdditive.id.neg

variable [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma relabel_cable (j : I) (v : ∀ i, Wire L (b i) I)
    {x y : Register B b I}
    (h : MapsByApproximateAction (fun i ↦ vecMulVec (v i) (Pi.single j 1)) x y) :
    relabel (fun i ↦ cable j (v i)) (pack x y) = pack x y :=
  relabel_eq_of_length (w.qiso_cable j v)
    ((((map_fst x y).sub (h.map.comp (map_snd x y))).pair (map_snd x y)).of_near
      (w.near_cable j v).symm) le_rfl

variable (L) in
lemma relabel_reflect (x : Register B b I) :
    relabel (fun _ ↦ reflect L) x = x :=
  relabel_eq_of_length (w.qiso_reflect L I)
    ((map_neg_self x).of_near (w.near_lamp_neg L I).symm) le_rfl

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
