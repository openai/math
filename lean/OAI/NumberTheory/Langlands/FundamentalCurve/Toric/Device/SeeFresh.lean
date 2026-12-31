module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot.SeeEmit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Device

/-!
# Wrapping an observer with fresh spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable [Fintype ι] [Nonempty ι]
open Link BS

namespace Device
variable (d : Device R rel)

/-- Move the fresh register after two left spectators. -/
def fresh (D B Z A : Reg R) :
    Link (Z ⊗ᵣ (D ⊗ᵣ B) ⊗ᵣ A) (D ⊗ᵣ B ⊗ᵣ Z ⊗ᵣ A) :=
  swL .. ≫ᵢ assoc ..

variable (X : Fleet rel A) (Y : Fleet rel B) (Z : Reg R)

omit [Fintype ι] [Nonempty ι] in
lemma put_fresh :
    d.put (Y.tensor ((0 : Fleet rel Z).tensor X)) =
      (0 ⊗ₛ (d.put (Y.tensor X)).mv (assoc ..).symm).mv (fresh _ _ Z _) := by
  have h :
      Y.tensor ((0 : Fleet rel Z).tensor X) =
      ((Y.tensor X).tensor (0 : Fleet rel Z)).mv
        (assoc .. ≫ᵢ (braid ..).before B) := by
    apply Fleet.ext
    intro i
    simp only [Fleet.tensor_apply, Fleet.zero_apply, Fleet.mv_apply, mv_seq, mv_assoc,
      mv_before, mv_braid]
  rw [h, ← d.mv_put, d.widen, ← mv_before, ← mv_braid (d.put _) (0 : BS Z)]
  unfold fresh
  routing

variable (S) {W : Reg R} {r a : ℝ}

omit [Fintype ι] [Nonempty ι] in
private lemma scale_see (e : On A W) (F : BS (B ⊗ᵣ A)) (s : ℝ) :
    ((ending e).see F).scale s = (ending e).see (F.scale s) := by
  simp [Shot.scale_see, ending, Shot.scale]

lemma at_zero (hr : 0 < r) (ha : 0 ≤ a)
    (e : On A W) (h : ∀ i, (S.x i ⊗ₛ 0).mv e = S.x i ⊗ₛ 0) :
    ((d.put (Y.tensor ((S.x.scale r).tensor (0 : Fleet rel W)))).mv
      (assoc ..).symm).scale (a/r) =
    (ending e).see ((d.emit S r Y).scale a) := by
  have ok : (ending e).Ok := ⟨free_zero, simple_zero⟩
  have f :
      (S.x.scale r).tensor (0 : Fleet rel W) =
      ((ending e).fleet ok S.x).scale r := by
    apply Fleet.ext
    intro i
    simp only [Fleet.tensor_apply, Fleet.scale_apply, Fleet.zero_apply, Shot.fleet_apply]
    simp only [Shot.view, ending, h, tensor_scale, zero_scale]
  rw [f, ← Shot.see_emit _ ok _ _ _ hr,
    scale_scale _ hr.le (div_nonneg ha hr.le), div_mul_cancel₀ _ hr.ne', scale_see]

lemma fresh_see (hr : 0 < r) (ha : 0 ≤ a) (W : Reg R) :
    (d.put (Y.tensor ((0 : Fleet rel Z).tensor
      ((S.x.scale r).tensor (0 : Fleet rel W))))).scale (a/r) =
    (0 ⊗ₛ (ending (refl _)).see ((d.emit S r Y).scale a)).mv (fresh ..) := by
  rw [put_fresh, ← mv_scale, tensor_scale, zero_scale, d.at_zero S Y hr ha (refl _)]
  exact fun _ => mv_refl _

end Device
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
