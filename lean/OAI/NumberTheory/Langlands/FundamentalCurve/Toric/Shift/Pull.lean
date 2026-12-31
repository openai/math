module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Season
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot

/-!
# Pullback preserves fee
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
variable (g : On A Q)

private def map (g : On A Q) (B W : Reg R) :
    Link ((B ⊗ᵣ A ⊗ᵣ W) ⊗ᵣ Q) (B ⊗ᵣ (A ⊗ᵣ Q) ⊗ᵣ W) :=
  assoc .. ≫ᵢ (swR .. ≫ᵢ g.after W).before B

private def sub (e : On A W) : On (A ⊗ᵣ Q) W :=
  g.symm.after W ≫ᵢ swR .. ≫ᵢ e.after Q ≫ᵢ swR .. ≫ᵢ g.after W

omit [Coherent R] in
private lemma cancel (e : On A W) :
    g.after W ≫ᵢ sub g e = swR .. ≫ᵢ e.after Q ≫ᵢ swR .. ≫ᵢ g.after W := by
  have h : g.symm.after W = (g.after W).symm := by cable
  rw [sub, h, ← assoc_seq, seq_symm, refl_seq]

omit [Coherent R] in
private lemma sub_id : sub g (refl (A ⊗ᵣ W)) = refl _ := by
  calc _ = (g.after W).symm ≫ᵢ g.after W := by unfold sub; cable
       _ = _ := by simp

private lemma see_sub (X : BS W) (e : On A W) (F : BS (B ⊗ᵣ A)) :
    Shot.see ⟨X, sub g e⟩ ((ending g).see F) =
      (Shot.see ⟨X, e⟩ F ⊗ₛ 0).mv (map g B W) := by
  simp only [Shot.see, ending, ← mv_after]
  rw [← mv_swR F (0 : BS Q) X]
  unfold map
  let j := (assoc B A Q).after W ≫ᵢ assoc B (A ⊗ᵣ Q) W
  trans (((F ⊗ₛ (0 : BS Q)) ⊗ₛ X).mv j).mv ((g.after W ≫ᵢ sub g e).before B)
  · unfold j; routing
  rw [cancel]; unfold j; routing

variable {d}

lemma Static.pull {F : BS (B ⊗ᵣ A)} (s : d.Static F) :
    (d.pull g).Static ((ending g).see F) := by
  intro i
  change Shot.see ⟨0, sub g (d.sh i)⟩ _ = Shot.see ⟨0,refl _⟩ _
  rw [← sub_id g, see_sub, see_sub, show Shot.mk 0 (d.sh i) = ending (d.sh i) from rfl,
    s i]
  rfl

variable [Fintype ι] [Nonempty ι] {w : Wheel ι Z}

lemma fee_pull (k : w.Season v T) (F : BS (B ⊗ᵣ A)) :
    (d.pull g).fee w v T ((ending g).see F) = d.fee w v T F := by
  have h i : ((d.pull g).shot i).see ((ending g).see F) =
      ((d.shot i).see F ⊗ₛ 0).mv (map g B W) :=
    see_sub ..
  simp only [fee, h, k.mv, k.trail]

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
