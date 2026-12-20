/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
open Classical
set_option synthInstance.maxSize 4096
variable (z : Params)

theorem okLocal_atPrime {p A} : z.OkLocal (z.atPrime p A) ↔
    ∀ σ, z.k.IntegralAt p (A σ) := by
  standardize
  constructor
  · intro h σ v i j
    have e := h (v.comp σ.symm.toRingEquiv.toRingHom) σ i j
    change ‖v (σ.symm (σ _))‖ ≤ 1 at e
    simpa using e
  · intro h v σ i j
    exact h σ (v.comp σ.toRingEquiv.toRingHom) i j

theorem okLocal_vertical {p A} :
    z.OkLocal (z.vertical p A) ↔ z.k.IntegralAt p A := by
  rw [vertical, okLocal_atPrime]
  standardize; simp

theorem OK.integralAt {z A} (h : OK z A) (p) : z.k.IntegralAt p A := by
  standardize with h
  exact fun v i j => finEmb_norm_le_one v ⟨_, h i j⟩

theorem OkB.okLocal {z A} (h : OkB z A) (p) : z.OkLocal (z.atPrime p A) :=
  (z.okLocal_atPrime).mpr (fun σ => (h σ).integralAt p)

theorem coherent_vertical (p A) : z.Coherent (z.vertical p A) := by
  standardize; intros; rfl

theorem coherent_unram [PlaceAPI] {p} (h : ¬ z.k.Ram p) (A : z.localMat p) :
    z.Coherent A := by
  standardize with h
  intro v g σ i
  rw [(PlaceAPI.unram_iff v).mp h g i, one_mul]

theorem vertical_one (p) : z.vertical p 1 = 1 := by standardize; rfl
theorem vertical_zero (p) : z.vertical p 0 = 0 := by standardize; rfl
theorem vertical_add (p A B) :
    z.vertical p (A+B) = z.vertical p A + z.vertical p B := by standardize; rfl
theorem vertical_neg (p A) : z.vertical p (-A) = -z.vertical p A := by standardize; rfl
theorem vertical_mul (p A B) :
    z.vertical p (A*B) = z.vertical p A * z.vertical p B := by standardize; rfl

theorem atPrime_one (p) : z.atPrime p 1 = 1 := by standardize; rfl
theorem atPrime_zero (p) : z.atPrime p 0 = 0 := by standardize; rfl
theorem atPrime_add (p A B) :
    z.atPrime p (A+B) = z.atPrime p A + z.atPrime p B := by standardize; rfl
theorem atPrime_neg (p A) : z.atPrime p (-A) = -z.atPrime p A := by standardize; rfl
theorem atPrime_mul (p A B) :
    z.atPrime p (A*B) = z.atPrime p A * z.atPrime p B := by standardize; rfl

theorem one_mulL {p} (A : z.localMat p) : 1*A = A := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [one_mul]

theorem mul_oneL {p} (A : z.localMat p) : A*1 = A := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [mul_one]

theorem scalar_commL {p} (x) (A : z.localMat p) :
    z.vertical p (z.scalar x) * A = A * z.vertical p (z.scalar x) := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  funext v σ
  simp

theorem powComm {p} (e) (A : z.localMat p) :
    z.vertical p (z.powMat p e) * A = A * z.vertical p (z.powMat p e) :=
  z.scalar_commL _ _

end Params

namespace Plates
open Params Classical
variable {plain : Bool} (z : Plates plain) [FlightPage z]

theorem fliesV {p A} (h : z.k.IntegralAt p A) (s m) : z.FliesV s p m m A :=
  z.flies_coherent ((z.okLocal_vertical).mpr h) (z.coherent_vertical ..) le_rfl le_rfl s

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.OK.flies
    {z : Plates plain} [FlightPage z] {A} (h : z.OK A) (s p m) : z.FliesV s p m m A :=
  z.fliesV (h.integralAt p) s m

theorem flies_pow (s p m) (e : ℕˢ) : z.FliesV s p m m (z.powMat p e) :=
  (z.ok_powMat p e).flies s p m

theorem fliesV_iff {s p m A} :
    z.FliesV s p m m A ↔ z.k.IntegralAt p A := by
  refine ⟨fun h => ?_, fun h => z.fliesV h _ _⟩
  have e := z.flies_ok h
  rwa [sub_self, powMat_zero, vertical_one, one_mulL, okLocal_vertical] at e

theorem sub_refl (s p m) : z.Sub s p m m :=
  z.sub_shape le_rfl le_rfl s p

theorem flies_to_sub {s p m n o A} (h : z.Sub s p n o) (j : z.Flies s p m n A) :
    z.Flies s p m o A := by
  rw [← z.one_mulL A]; exact z.flies_mul h j

theorem flies_from_sub {s p m n o A} (h : z.Flies s p n o A) (j : z.Sub s p m n) :
    z.Flies s p m o A := by
  rw [← z.mul_oneL A]; exact z.flies_mul h j

theorem Sub.trans {z : Plates plain} [FlightPage z] {s p m n o} (h : Sub z s p m n) (j : z.Sub s p n o) :
    z.Sub s p m o :=
  z.flies_to_sub j h

theorem flies_twist_neg (s p m e) :
    z.FliesV s p (m.twist e) m (z.powMat p (-e)) := by
  have h := z.flies_twist s p (m.twist e) (-e)
  rwa [← Mode.twist_add, add_neg_cancel, Mode.twist_zero] at h

theorem twist_flies {s p m n A} (h : z.Flies s p m n A) (e) :
    z.Flies s p (m.twist e) (n.twist e) A := by
  have g := z.flies_mul (z.flies_twist s p n e) (z.flies_mul h (z.flies_twist_neg s p m e))
  have assoc (A B C : z.localMat p) : A*(B*C) = A*B*C := by
    have f := z.finite; standardize with f
    let := @Fintype.ofFinite _ f
    rw [mul_assoc]
  rwa [← z.powComm (-e), assoc, ← vertical_mul, ← powMat_add, add_neg_cancel,
    powMat_zero, vertical_one, one_mulL] at g

theorem Sub.twist {z : Plates plain} [FlightPage z] {s p m n} (h : Sub z s p m n) (e) :
    z.Sub s p (m.twist e) (n.twist e) :=
  z.twist_flies h e

theorem fliesB_add {s p m n A B}
    (h : z.FliesB s p m n A) (j : z.FliesB s p m n B) :
    z.FliesB s p m n (A+B) := by
  rw [FliesB, atPrime_add]
  exact z.flies_add h j

theorem fliesB_mul {s p m n o A B}
    (h : z.FliesB s p n o A) (j : z.FliesB s p m n B) :
    z.FliesB s p m o (A*B) := by
  rw [FliesB, atPrime_mul]
  exact z.flies_mul h j

theorem fliesB_neg {s p m n A} (h : z.FliesB s p m n A) :
    z.FliesB s p m n (-A) := by
  rw [FliesB, atPrime_neg]
  exact z.flies_neg h

theorem fliesV_add {s p m n A B}
    (h : z.FliesV s p m n A) (j : z.FliesV s p m n B) :
    z.FliesV s p m n (A+B) := by
  rw [FliesV, vertical_add]
  exact z.flies_add h j

theorem fliesV_mul {s p m n o A B}
    (h : z.FliesV s p n o A) (j : z.FliesV s p m n B) :
    z.FliesV s p m o (A*B) := by
  rw [FliesV, vertical_mul]
  exact z.flies_mul h j

theorem fliesV_neg {s p m n A} (h : z.FliesV s p m n A) :
    z.FliesV s p m n (-A) := by
  rw [FliesV, vertical_neg]
  exact z.flies_neg h

end Plates
end OAI.NumberTheory.RankCircuits.Square
