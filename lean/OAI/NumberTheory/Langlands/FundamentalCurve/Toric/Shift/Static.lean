module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Season
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LinkSp

/-!
# Shot arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {ι : Type} {W Q Z : Reg R} {v : R.Place} {T : ℝ}

namespace Shift
open Link BS
variable (d : Shift ι A W)

lemma see_add (F L : BS (B ⊗ᵣ A)) (i : ι) :
    (d.shot i).see (F+L) = (ending (d.sh i)).see F + (d.shot i).see L := by
  unfold shot ending Shot.see
  dsimp
  rw [← mv_add, ← add_tensor, zero_add]

lemma static_noise {L : BS A}
    (h : ∀ i, (L ⊗ₛ (0 : BS W)).mv (d.sh i) = L ⊗ₛ 0) (B : Reg R) :
    d.Static ((0 : BS B) ⊗ₛ L) := by
  intro i
  rw [Shot.tensor_see, Shot.tensor_see]
  simp only [Shot.view, ending, mv_refl, h]

variable [Fintype ι] [Nonempty ι] {w : Wheel ι Z} (k : w.Season v T)
include k

lemma fee_add [v.canSpec.Good] [Excess R]
    {F G : BS (B ⊗ᵣ A)} (f : F.Free) (g : G.Free) (s : d.Static G) :
    d.fee w v T (F+G) ≤ d.fee w v T F := by
  let a := (assoc B A W).symm
  let e i := (assoc B A W ≫ᵢ (d.sh i).before B) ≫ᵢ a
  have h i : (G ⊗ₛ 0).mv (e i) = G ⊗ₛ 0 := by
    rw [mv_seq]
    change ((ending _).see G).mv a = _
    rw [s, Shot.see]
    unfold ending a
    routing
  let c (F : BS (B ⊗ᵣ A)) := w.cost v T fun i => (F ⊗ₛ ind d.x).mv (e i)
  have l F : c F = d.fee w v T F := by
    unfold c e
    simp_rw [mv_seq _ _ a]
    exact k.mv _ a
  rw [← l, ← l]
  exact k.add_hold f g d.x e h

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
