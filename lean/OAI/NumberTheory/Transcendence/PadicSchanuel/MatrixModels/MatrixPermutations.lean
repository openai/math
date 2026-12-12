module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ApproximateMatrixAction

/-!
# Permutations realizing modular matrix actions

State an exact action of the modular general linear group by permutations of binary
labels. It agrees asymptotically with the inverse matrix action, and the coordinate
functions satisfy exact equivariance and summation laws.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Equiv

@[expose] section

abbrev Lamp (b : ℕ) (I : Type) := Bits (b * (2 * Nat.card I))

lemma card_lamp (b : ℕ) (I : Type) [Finite I] :
    Nat.card (Lamp b I) = Nat.card (ComplexDigits b I) := by
  rw [Nat.card_zmod, Nat.card_fun, Nat.card_prod, Nat.card_zmod, pow_mul, pow_mul, sq]

variable (L : ℕ) (I : Type) [Fintype I] [DecidableEq I]

structure MatrixPermutationModel (b : ℕ) where
  fly : GL I (R L b) →* Perm (ComplexDigits b I)
  lamp : ComplexDigits b I ≃ Lamp b I
  pay : I → Wire L b I → ComplexDigits b I → Lamp b I

instance (b : ℕ) : Nonempty (MatrixPermutationModel L I b) := by
  obtain ⟨e⟩ := Finite.card_eq.mp (card_lamp b I).symm
  exact ⟨⟨1, e, 0⟩⟩

variable {L I}

/-- Exact requirements. -/
structure MatrixPermutationModel.Correct {b : ℕ} (d : MatrixPermutationModel L I b) : Prop where
  twist (j : I) (v : Wire L b I) (g : GL I (R L b)) (x : ComplexDigits b I) :
    d.pay j v (d.fly g x) = d.pay j (g⁻¹.val *ᵥ v) x
  total (x : ComplexDigits b I) :
    ∑ j, d.pay j (Pi.single j 1) x = d.lamp x

/-- Requirements on the family of devices for one L and slot type. -/
structure MatrixPermutationModel.Good (d : ∀ b, MatrixPermutationModel L I b) : Prop where
  correct (b) : (d b).Correct
  near {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b)
    (g : ∀ i, GL I (R L (b i))) :
    s.Near (fun i x ↦ (d (b i)).fly (g i) x)
      (fun i ↦ approximateAction (g i)⁻¹.val)
  quasi {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) :
    s.QuasiAdditive (fun i x ↦ (d (b i)).lamp x)
  delivered {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b)
    (j : I) (v : ∀ i, Wire L (b i) I) :
    s.Near
      (fun i x ↦ (d (b i)).lamp.symm ((d (b i)).pay j (v i) x))
      (fun i ↦ approximateAction (vecMulVec (v i) (Pi.single j 1)))

/-- Assembly node: there exist good devices. -/
class HasMatrixPermutationModels : Prop where
  solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    ∃ d : ∀ b, MatrixPermutationModel L I b, MatrixPermutationModel.Good d

end

variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

open Classical in
private def devices (L : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    ∀ b, MatrixPermutationModel L I b :=
  if h : ∃ d : ∀ b, MatrixPermutationModel L I b, MatrixPermutationModel.Good d then h.choose else Classical.ofNonempty

/-- The exact representation on the physical bus. -/
def fly : GL I (R L b) →* Perm (ComplexDigits b I) :=
  (devices L I b).fly

/-- Macroscopically quasi-additive. -/
def lampNumber (L : ℕ) : ComplexDigits b I ≃ Lamp b I :=
  (devices L I b).lamp

/-- Cycle payment from the input bus, for external recipient slot. -/
def pay : I → Wire L b I → ComplexDigits b I → Lamp b I :=
  (devices L I b).pay

variable [Fact L.Prime] [HasMatrixPermutationModels]

private theorem good : MatrixPermutationModel.Good (devices L I) := by
  rw [devices, dite_eq_left (HasMatrixPermutationModels.solution L I)]
  exact (HasMatrixPermutationModels.solution L I).choose_spec

theorem pay_fly (j : I) (v : Wire L b I) (g : GL I (R L b)) (x : ComplexDigits b I) :
    pay j v (fly g x) = pay j (g⁻¹.val *ᵥ v) x :=
  (good.correct b).twist ..

theorem total_pay (x : ComplexDigits b I) :
    ∑ j, pay (L := L) j (Pi.single j 1) x = lampNumber L x :=
  (good.correct b).total ..

theorem total_pay_col (g : GL I (R L b)) (x : ComplexDigits b I) :
    ∑ j, pay j (g.val.col j) x = lampNumber L (fly (g⁻¹) x) := by
  rw [← total_pay]
  simp_rw [pay_fly, inv_inv, mulVec_single_one]

namespace CompatibleRadixScale

variable {ι : Type} {s : Scale ι} {a : ι → ℕ} (w : CompatibleRadixScale s a)
include w

theorem near_fly (g : ∀ i, GL I (R L (a i))) :
    s.Near (fun i x ↦ fly (g i) x) (fun i ↦ approximateAction (g i)⁻¹.val) :=
  good.near w g

theorem near_fly_symm (g : ∀ i, GL I (R L (a i))) :
    s.Near (fun i x ↦ (fly (g i)).symm x) (fun i ↦ approximateAction (g i).val) := by
  simpa only [map_inv, inv_inv, Perm.inv_def] using w.near_fly (fun i ↦ (g i)⁻¹)

theorem quasi_fly (g : ∀ i, GL I (R L (a i))) :
    s.QuasiAdditive (fun i x ↦ fly (g i) x) :=
  (w.near_fly g).symm.quasi (w.quasi_approximateAction _)

variable (L I) in
theorem quasi_lampNumber :
    s.QuasiAdditive (fun i (x : ComplexDigits (a i) I) ↦ lampNumber L x) :=
  good.quasi w

theorem near_pay (j : I) (v : ∀ i, Wire L (a i) I) :
    s.Near
      (fun i x ↦ (lampNumber L).symm (pay j (v i) x))
      (fun i ↦ approximateAction (vecMulVec (v i) (Pi.single j 1))) :=
  good.delivered w j v

variable (L I) in
/-- Reflection of the external lamp. -/
theorem near_lamp_neg :
    s.Near
      (fun i (y : ComplexDigits (a i) I) ↦ (lampNumber L).symm (-(lampNumber L y)))
      (fun _ y ↦ -y) :=
  ((w.quasi_lampNumber L I).symm.map_neg
    (fun i (y : ComplexDigits (a i) I) ↦ lampNumber L y)).congr_right
      (fun _ _ ↦ by rw [symm_apply_apply])

/-- Cable subtraction. -/
theorem near_lamp_sub_pay (j : I) (v : ∀ i, Wire L (a i) I) :
    s.Near
      (fun i (p : ComplexDigits (a i) I × ComplexDigits (a i) I) ↦
        (lampNumber L).symm (lampNumber L p.1 - pay j (v i) p.2))
      (fun i p ↦ p.1 - approximateAction (vecMulVec (v i) (Pi.single j 1)) p.2) := by
  refine ((w.quasi_lampNumber L I).symm.map_sub
    (fun i (p : ComplexDigits (a i) I × ComplexDigits (a i) I) ↦ lampNumber L p.1)
    (fun i p ↦ pay j (v i) p.2)).trans ?_
  exact Scale.Near.sub (.of_forall fun _ _ ↦ symm_apply_apply ..)
    ((w.near_pay j v).comp_right fun _ ↦ Prod.snd)

end CompatibleRadixScale

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
