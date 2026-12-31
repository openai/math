module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.MixScore
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Volume
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Accuracy of row tests -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]

namespace Receiver

variable (r : Receiver F D)

variable {A : Blend R} {g : Prism R (E.L.obj A.val)}
variable {W U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K L : Type} [Fintype K] [Fintype L]


open MixScore

lemma fidelity {w : Pitch E A W} {a : ↥g.code → Pitch E A U}
    {c : E.S.obj U ⟶ N} {δ η : ℝ} (pay : Fintype.card K * δ ≤ η)
    (eq : ExactBeat g w) (check : SignedBeat c a δ)
    (s : K → ↥g.code) (o : K → Bool) :
    Accurate (r.echo w.note) (r.crossSound (fun i => a (s i)) o c)
      (r.view g).z (r.crossTest s o) η := by
  constructor
  · rw [r.anchor,eq.1,r.play_zero]
    rfl
  · erw [show (r.view g).z = r.play g.κ ≫ₐ (r.seat A).hom from rfl,
      (len D).rk_seq_monic _ (r.seat A).hom_monic,echo,(len D).rk_epic_seq (r.seat A).inv_epic,
      r.loudness,r.loudness,eq.2, ←r.volume_hit]
    exact ((len D).iso (r.seat A)).ge
  obtain ⟨i,mono,k⟩ := check
  have m : (r.play i).Monic := by
    apply (len_faithful D).monic_of_rk
    rw [r.loudness,r.volume_hit,mono]
  let z := (r.view g).z
  have p (b) : pair z ≫ₐ pin b = pin b ≫ₐ z := by cases b <;> simp [pin,chord,pair]
  intro U' f
  erw [← (len D).rk_seq_monic (f ≫ₐ r.crossTest s o) m]
  refine (Volume.abs_diff ..).trans ?_
  erw [Mor.seq_assoc,←Mor.seq_sub]
  refine ((len D).rk_seq_le_right ..).trans (le_trans ?_ pay)
  erw [crossTest,crossSound,Mor.sum_seq,Mor.seq_sum,←Finset.sum_sub_distrib,
    ← nsmul_eq_mul,← Finset.card_univ,←Finset.sum_const]
  refine (Volume.rk_sum ..).trans (Finset.sum_le_sum fun j _ => ?_)
  erw [Mor.seq_assoc,← Mor.seq_assoc (pair z),p,Mor.seq_assoc,
    Mor.seq_assoc,←Mor.seq_sub]
  refine ((len D).rk_seq_le_right ..).trans ?_
  rw [← Mor.seq_assoc z,r.anchor,r.view_sign,
    show (r.view g).h = r.play g.h from rfl]
  erw [← r.play_comp,←r.play_comp,←r.play_comp,←r.play_sub,r.loudness]
  simpa [Category.assoc] using k (s j)

lemma rel_unfold (s : K → ↥g.code) (t : L → ↥g.code) :
    (r.view g).rel (fun i => (s i).1) (fun i => (t i).1) =
      (pair (r.view g).z).push (r.crossTest (Sum.elim s t)
        (Sum.elim (fun _ => false) (fun _ => true))).ker := by
  rw [crossTest,Fintype.sum_sum_type]
  rfl

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
