module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Watt
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic

/-!
# Identity power
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial

open CategoryTheory.Langlands


open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : Aerial C}

open TailTensor

lemma speaker_unit {A : Ac} [Abel A] [TauDepth A] [Measured A]
    [LocalCore A] [SemTensor A] [TailTensor A]
    {B : A} (W : ℝ) (x : Sb B) :
    speaker W (winUnit A) x = (winTail W B).push x := by
  rw [speaker, Sb.tensor_top]
  change (x.incl ▷ₐ _).range = _
  calc
    _ = (winTail W x.obj ≫ₐ x.incl ▷ₐ _).range := by
        rw [Mor.range_seq, (winTail_epi _ _).range, Mor.push_top]
    _ = _ := by rw [← winTail_nat, Mor.range_seq, Sb.range_incl]

variable [∀ i, Subsingleton (Eval (C i))]

lemma off_size (i : I) :
    len (C i) (win 1 (tUnit (FB (C i)))) = 1 := by
  obtain ⟨e, he⟩ := Rates.scalar_eval (C := C i)
  rw [← he]
  exact evlen_unit e

def off (X : Aerial C) : Watt X where
  target := X
  gain := ⟨fun i => tUnit (FB (C i)), fun i => by rw [off_size]; exact one_pos⟩
  plug i := tRUnit _
  unit i := (by simp [boost, Booster.rank, off_size])

def offFeeds (X Y Z : Aerial C) :
    Booster.Feeds X.off.gain Y.off.gain Z.off.gain where
  feed _ := (tLUnit _).symm

lemma Sends.watt_off (s : Sends X Y Z) :
    s.watt X.off Y.off Z.off (offFeeds X Y Z) = s := by
  refine congrArg Sends.mk (funext fun i => ?_)
  change (tRUnit (Z.bundle i)).inv ≫ₐ
      ((s.send i ⊗ₐ (tLUnit _).inv) ≫ₐ (tInterchange ..).hom) ≫ₐ
      (tRUnit _).hom ⊗ₐ (tRUnit _).hom = _
  rw [Mor.seq_assoc, tInterchange_rUnit, ← Mor.seq_assoc (_ ⊗ₐ _), ← tMap_seq,
    IsoA.inv_hom, Mor.seq_aid, tRUnit_nat, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

lemma pulse_off (v : Viewport U) (i) (x : Sb (X.bus v i)) :
    X.off.pulse v i x = x := by
  have h : speaker (v.W i) (X.off.gain.bundle i) x =
      (X.off.link v i).inv.push x := speaker_unit _ _
  erw [Watt.pulse, h, ← Mor.seq_push, IsoA.inv_hom]
  exact Mor.aid_push _

variable [Serre.Available.{u}]

lemma play_off (v : Viewport U) (x : Sb (X.base v)) :
    X.off.play v x = x := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  rw [Watt.play_sub]
  exact congrArg (X.sub v) (funext fun i => pulse_off v i _)

lemma record_off (v : Viewport U) (x : X.Pic v) :
    X.off.record v x = x := Snapshot.ext (play_off v x.val)

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
