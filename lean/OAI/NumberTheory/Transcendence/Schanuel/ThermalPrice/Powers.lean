module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Triangle
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Envelope

/-!
# Local prices from the growth of tensor powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

lemma Admits.mint {q} (hq : Admits v c t w q) (he : q 1 = 1)
    (hm : ∀ s r, q (s*r) = q s * q r) (ht : 0 < t) (hw : 0 < w) :
    ∃ P : LocalPrice v c t, P.Weak w ∧ ∀ s, P.val s ^ w⁻¹ = q s := by
  let p (s) := q s ^ w
  have eq (s) : p s ^ w⁻¹ = q s := Real.rpow_rpow_inv (hq.nn s) hw.ne'
  refine ⟨⟨p,{
    tpos := ht
    nn := fun _ => Real.rpow_nonneg (hq.nn _) _
    zero := by simp [p,hq.zero,Real.zero_rpow hw.ne']
    one := by simp [p,he]
    mul := by intro s r; simp [p,hm,Real.mul_rpow (hq.nn s) (hq.nn r)]
    pay := by
      intro X Y _ _ _ _ L N x y d D
      refine (Real.rpow_le_rpow (hq.nn _) (hq.pay D) hw.le).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg D.nn _) (hq.nn _),
        Real.rpow_inv_rpow D.nn hw.ne']
  }⟩, ?_, eq⟩
  intro X _ _ L x y
  let := Fintype.ofFinite X
  change p _ ^ _ ≤ p _ ^ _ + p _ ^ _
  simpa only [eq] using hq.plus L x y

variable [Fintype X] [Nonempty X]

/-- Harvested through powers -/
def PowerGrowth (P : LocalPrice v c t) (w : ℝ) (L : Layout Plane X) (x : X → K) : Prop :=
  ∀ a, P.log L x < a → ∀ᶠ n : ℕ in atTop,
    Envelope.val v c t w (L.pow n) (tpow x n) < Real.exp (n * a) ^ w⁻¹

lemma exists_price [NumberField K] (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) :
    ∃ P : LocalPrice v c t, P.Weak w ∧ PowerGrowth P w L x := by
  have wp := ht.trans_le hw
  obtain ⟨p,hp,he,pe⟩ := Envelope.start v c ht hw
  obtain ⟨q,hq,hqe,hqm,high⟩ := hp.find he (planeTensor L x)
  obtain ⟨P,hP,qP⟩ := hq.mint hqe hqm ht wp
  refine ⟨P,hP, fun a ha => ?_⟩
  have h : q (planeTensor L x) < Real.exp a ^ w⁻¹ := by
    rw [← qP]
    exact Real.rpow_lt_rpow (P.nn _ _) ((P.exp_log L hx).symm.trans_lt (Real.exp_lt_exp.mpr ha))
      (inv_pos.mpr wp)
  filter_upwards [high _ h] with n hn
  rw [← pe, planeTensor_pow, Real.exp_nat_mul, ← Profile.pow_rpow_comm (Real.exp_pos _).le]
  exact hn

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
