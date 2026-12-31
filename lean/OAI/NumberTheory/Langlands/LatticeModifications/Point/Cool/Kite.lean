module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Camtensor
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Secants in a large camera window -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Abel C] {ι : Type}

lemma mapSup {X Y : C} (f : Mor X Y) (s : Finset ι) (g : ι → Sb X) :
    f.push (s.sup g) = s.sup fun i => f.push (g i) := by
  apply eq_of_forall_ge_iff; intro
  simp only [Mor.push_le_iff,Finset.sup_le_iff]

variable [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {X Y Z : FB C}
  [GenericKit.{0}]
  (a : Camera X) (g : IsoA (X ⊗ₒ Y) Z)


public lemma stripe (l : Finset ι)
    (s : ι → Sb (gen C X)) (t : ι → Sb (gen C Y)) (u : ι → Sb (gen C Z))
    (merge : ∀ i, ((gen C).map g.hom).push ((s i).tensor (t i)) = u i)
    {W H} (le : H ≤ W) {B : ℝ} :
    let lot := (a.addOn g).push W (l.sup fun i => genTail W H (u i))
    let pack (h : ℝ) := l.sup fun i =>
        (a.push H (genRed H (s i))).tensor (genTail H h (t i))
    gap lot ((tau (H-B) _).push lot) = gap (pack H) (pack B) := by
  intro lot pack
  have p : (tau (H-B) _).push (pack H) = pack B := by
    dsimp only [pack]
    rw [mapSup]
    refine Finset.sup_congr rfl (fun i _ => ?_)

    rw [tau_tensor,Sb.push_tensor,Mor.aid_push,genTail_self]
    rfl
  have e : lot = (up (a.addOn g).stage le).push (pack H) := by
    unfold lot Camera.push pack
    rw [mapSup,mapSup]
    refine Finset.sup_congr rfl (fun i _ => ?_)
    rw [genTail_of_le le,← Mor.seq_push,up_nat,Mor.seq_push,
      genTail_self, ← Camera.addOn_push a g,merge]
  rw [e,← Mor.seq_push,← tau_nat,Mor.seq_push,← p,Mor.gap_gc,(monic_up _ le).pull_push]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
