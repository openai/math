module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay

/-! Masks by finsets of labels. Rotation of a single cut on each smaller mask. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Tiles _root_.MeasureTheory

variable {K : Sky} {ι : Type}

structure Stamps (K : Sky) (ι : Type) where
  tag : K.Z → ι
  measurable (i) : MeasurableSet {z | tag z = i}

namespace Stamps

variable (a : Stamps K ι) {X : Shape K}

def part (s : Finset ι) : Shutter K where
  set := {z | a.tag z ∈ s}
  meas := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      simpa [Set.ofPred_or] using (a.measurable i).union ih

@[simp] theorem set_part (s : Finset ι) : (a.part s).set = {z | a.tag z ∈ s} := rfl

@[simp] theorem empty : a.part ∅ = ⊥ := by ext; simp

@[simp] theorem univ [Fintype ι] : a.part Finset.univ = ⊤ := by ext; simp

theorem union [DecidableEq ι] (s t : Finset ι) : a.part (s ∪ t) = a.part s ⊔ a.part t := by
  ext; simp

theorem disjoint {s t : Finset ι} (hd : Disjoint s t) :
    Disjoint (a.part s).set (a.part t).set :=
  Set.disjoint_left.mpr fun _ hs ht => Finset.disjoint_left.mp hd hs ht


def pixel [Fintype ι] [Nonempty ι] (X : Shape K) : Pixel X where
  pane := ι
  shape i := (a.part {i}).shape X
  partition := {
    side := fun _ => rfl
    mask := fun i => (a.part {i}).mask _
    ae := by
      refine .of_forall fun z => ?_
      rw [Fintype.sum_eq_single (a.tag z)]
      · simp
      · exact fun i h => by simp [h.symm]
  }

theorem pixels [Fintype ι] [Nonempty ι] (X : Shape K) (i : ι) (z)
    (h : ((a.pixel X).shape i).thick z ≠ 0) : a.tag z = i := by
  contrapose! h
  simp [pixel, h]

end Stamps

namespace Shutter

variable {S : Static} {F : Surface K S} (hf : F.SlotLaw)
  {X : Shape K} (px : Pixel X) {A : Alphabet} (x : (F.slot X).Flag A)
  (g : px.pane → Equiv.Perm A) (t : ℝ)

include hf

theorem proj_rot (i) :
    (F.proj px.partition i).cut ((px.rotate g x).ge t) =
      (F.slot _).push (pull (g i)) ((F.proj px.partition i).cut (x.ge t)) := by
  change (px.proj F i).cut _ = (F.slot _).push _ ((px.proj F i).cut _)
  rw [← Beam.ge_flag, px.proj_rotate hf, rename, Rack.ge_run, Beam.ge_flag]

theorem rk_rot : rk ((px.rotate g x).ge t) = rk (x.ge t) := by
  rw [(hf.split px.partition).rk_eq, (hf.split px.partition).rk_eq (x.ge _)]
  simp_rw [proj_rot hf, Rack.rk_push]

theorem cut_rot (a : Stamps K px.pane)
    (hon : ∀ i z, (px.shape i).thick z ≠ 0 → a.tag z = i)
    (p : Shutter K) (i) (hp : ∀ z ∈ p.set, a.tag z = i) :
    p.cut ((px.rotate g x).ge t) = (F.slot X).push (pull (g i)) (p.cut (x.ge t)) := by
  have h : (p.shape X).Starts (px.shape i) := by
    filter_upwards [px.partition.ae] with z hz
    by_cases hm : z ∈ p.set
    · rw [thick, Set.indicator_of_mem hm, hz, Fintype.sum_eq_single i]
      · exact fun j h => not_ne_iff.mp (fun hj => h ((hon j z hj).symm.trans (hp z hm)))
    rw [thick, Set.indicator_of_notMem hm]
    exact Profile.nonneg_apply _ _
  have factor (c : (F.slot X).Cut A) :
      p.cut c = F.into (p.mask X).starts ((F.crop h).cut ((F.proj px.partition i).cut c)) := by
    rw [cut_into p hf]
    unfold Surface.res
    rw [hf.crop_trans h (px.partition.mask i).starts]
    rfl
  rw [factor, factor (x.ge _), proj_rot hf, Beam.cut_push, hf.into_push]

theorem rotate_finite (hx : X.Regular) (hr : ∀ i, (px.shape i).Regular)
    (h : (F.fee X).bill (x.ge t) < ⊤) :
    (F.fee X).bill ((px.rotate g x).ge t) < ⊤ :=
  (hf.bill_relabel_le px.partition hx hr _ (proj_rot hf px x g t)).trans_lt
    (EReal.add_lt_top h.ne (EReal.coe_ne_top _))

end Shutter
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
