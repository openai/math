module

public import OAI.NumberTheory.Langlands.Near.Trail
import OAI.NumberTheory.Langlands.Near.Tow
import OAI.NumberTheory.Langlands.Near.Patch

/-!
# Linear harness: putting matrix bands in trivial coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H]

namespace Trail

open ArithmeticGeometry.Langlands

/-- Identification y (in model band false,false) ↦ actual band (u,v).
It's linear over all scalar rows; need not respect value at the eye, but
respects the eye kernel. -/
structure Harness (T : Trail p n H) (I : Region) [I.IsBounded]
    (δ : ℝ) (u v : Bool) where
  on : Panel p n I H ≃ₗ[FieldRow p I H] Panel p n I H
  iso (Y) : ‖on Y‖ = ‖Y‖
  close (Y) : ‖on Y - Y‖ ≤ δ * ‖Y‖
  band (Y) : T.Band u v (on Y) ↔ T.Band false false Y
  kernel (Y) : eye (on Y) = 0 ↔ eye Y = 0

variable {T : Trail p n H} {u v : Bool} {δ : ℝ}

namespace Harness
variable (h : T.Harness I δ u v)

lemma iso_symm (X) : ‖h.on.symm X‖ = ‖X‖ := by
  rw [← h.iso,LinearEquiv.apply_symm_apply]

lemma band_symm {X} (hx : T.Band u v X) : T.Band false false (h.on.symm X) := by
  rwa [← h.band,LinearEquiv.apply_symm_apply]

lemma kernel_symm {X} (hx : eye X = 0) : eye (h.on.symm X) = 0 := by
  rwa [← h.kernel,LinearEquiv.apply_symm_apply]

include h in
lemma raise (a : Mat n (Glass p I)) :
    ∃ X, T.Band u v X ∧ eye X = a ∧ ‖X‖ ≤ ‖a‖ := by
  let Y := h.on.symm (pour (FieldRow p I H) a)
  let Z := pour (FieldRow p I H) (eye Y)
  refine ⟨h.on Z,(h.band _).mpr (Band.const _),?_,?_⟩
  · have k : eye (Z-Y) = 0 := by rw [map_sub]; exact sub_self _
    have := (h.kernel _).mpr k
    rw [map_sub,map_sub,sub_eq_zero] at this
    rw [this]
    unfold Y
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · rw [h.iso]
    exact (pour_le _).trans ((eye_le _).trans ((h.iso_symm _).trans_le (pour_le _)))

lemma comm_error (d : 0 ≤ δ) (L : Panel p n I H →+ Panel p n I H)
    (b : ∀ X, ‖L X‖ ≤ ‖X‖) (Y : Panel p n I H) :
    ‖L (h.on Y) - h.on (L Y)‖ ≤ δ * ‖Y‖ := by
  apply NA.sub_trans_le (y := L Y)
  · rw [← map_sub]
    exact (b _).trans (h.close _)
  · rw [norm_sub_rev]
    exact (h.close _).trans (mul_le_mul_of_nonneg_left (b _) d)

end Harness

variable [IsTopologicalGroup H] [CompactSpace H]

lemma harness (s : Safe I T.S) (d : δ < 1)
    (small : ∀ k, ‖T.mat k - 1‖ ≤ δ/2) (u v) :
    Nonempty (T.Harness I δ u v) := by
  have o : ‖(1 : Panel p n I H)‖ ≤ 1 := mat_one norm_one.le
  obtain ⟨B,b,g⟩ := rope s d small v
  obtain ⟨A,a,f⟩ := rope s d small u
  obtain ⟨B',pb,lb,rb,tb',_⟩ :=
    patch o (T.pool I) (T.closed_pool I) b.pool (g.trans_lt d)
  obtain ⟨A',pa,la,ra,ta',f'⟩ :=
    patch o (T.pool I) (T.closed_pool I) a.pool (f.trans_lt d)
  have b' := b.inv pb lb rb
  have a' := a.inv pa la ra
  have tb : ‖B‖ ≤ 1 := by simpa using NA.add_le (g.trans d.le) o
  have ta : ‖A‖ ≤ 1 := by simpa using NA.add_le (f.trans d.le) o
  have l (Y) : B'*(B*Y*A')*A = Y := by
    rw [mul_assoc,mul_assoc,la,mul_one,← mul_assoc,lb,one_mul]
  let e : Panel p n I H ≃ₗ[FieldRow p I H] Panel p n I H := {
    toFun Y := B*Y*A'
    invFun X := B'*X*A
    map_add' _ _ := by rw [mul_add, add_mul]
    map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc]; rfl
    left_inv := l
    right_inv X := by
      dsimp only
      rw [mul_assoc,mul_assoc,ra,mul_one,← mul_assoc,rb,one_mul]
  }
  refine ⟨e,?_,?_,?_,?_⟩
  · intro Y
    refine le_antisymm ((mul_small ta').trans (small_mul tb))
      ((congrArg norm (l Y).symm).trans_le ?_)
    exact (mul_small ta).trans (small_mul tb')
  · intro Y
    change ‖B*Y*A'-Y‖ ≤ _
    refine NA.sub_trans_le (y:=Y*A') ?_ ?_
    · have : B*Y-Y = (B-1)*Y := by rw [sub_mul,one_mul]
      rw [← sub_mul,this]
      exact (mul_small ta').trans
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _)))
    · have : Y*A'-Y = Y*(A'-1) := by rw [mul_sub,mul_one]
      rw [this,mul_comm δ]
      exact (norm_mul_le ..).trans
        (mul_le_mul_of_nonneg_left (f'.trans f) (norm_nonneg _))
  · intro Y
    exact ⟨fun m => (l Y) ▸ (b'.mul m).mul a, fun m => (b.mul m).mul a'⟩
  · intro Y
    change eye (B*Y*A') = _ ↔ _
    constructor <;> intro h
    · rw [← l Y,map_mul,map_mul,h,mul_zero,zero_mul]
    · rw [map_mul,map_mul,h,mul_zero,zero_mul]

end Trail
end OAI.NumberTheory.Langlands.Near
