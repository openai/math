module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

/-!
# Both facets of a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

abbrev Cut (X : Shape c.sky) i := (L.base.slot X).Cut i

theorem ne : (L.r s).y ≠ (L.r s.flip).y := by
  cases s
  · exact L.ne'
  · exact L.ne'.symm

def facet (x : L.Cut X i) : (L.r s).Pan (b.spark i) :=
  Classical.epsilon (fun a =>
    (L.r s).Trail c (s.form X.thick) a ((L.deck s).read x))

theorem facet_eq {x : L.Cut X i} {a}
    (h : (L.r s).Trail c (s.form X.thick) a ((L.deck s).read x)) :
    L.facet s x = a := by
  have ex : ∃ a, (L.r s).Trail c (s.form X.thick) a ((L.deck s).read x) := ⟨a,h⟩
  exact Trail.unique (Classical.epsilon_spec ex) h

theorem tied (x : L.Cut X i) :
    (L.r s).Tied (L.r s.flip) c (board c) (s.form X.thick)
      (L.facet s x) (L.facet s.flip x) ((L.deck s).read x) ((L.deck s.flip).read x) := by
  obtain ⟨a,d,h⟩ := (L.realized X i _ _).mpr ⟨x,rfl,rfl⟩
  have k₁ := L.facet_eq .low h.left
  have k₂ := L.facet_eq .high h.right
  cases s <;> simp only [Side.flip,k₁,k₂]
  · exact h
  · exact h.symm

theorem trail (x : L.Cut X i) :
    (L.r s).Trail c (s.form X.thick) (L.facet s x) ((L.deck s).read x) :=
  (L.tied s x).left

theorem pair (x : L.Cut X i) :
    (L.r s).Paired (L.r s.flip) c.q (board c) (inflate c.q (s.form X.thick))
      (L.facet s x) (L.facet s.flip x) :=
  (L.tied s x).paired

theorem fits (x : L.Cut X i) :
    (L.r s).Fits (inflate c.q (s.form X.thick)) (L.facet s x) :=
  (L.pair s x).fits

theorem ready (x : L.Cut X i) :
    (L.r s).Ready (L.facet s x) := (L.pair s x).ready

theorem has_pair {a : (L.r .low).Pan (b.spark i)} {d : (L.r .high).Pan (b.spark i)}
    (h : (L.r .low).Paired (L.r .high) c.q (board c) (inflate c.q X.thick) a d) :
    ∃ x : L.Cut X i, L.facet .low x = a ∧ L.facet .high x = d := by
  obtain ⟨u,v,k⟩ := Tied.exists_ink L.ne' h
  obtain ⟨x,rfl,rfl⟩ := (L.realized X i u v).mp ⟨_,_,k⟩
  exact ⟨x, L.facet_eq _ k.left, L.facet_eq _ k.right⟩

theorem facet_le {x y : L.Cut X i} : L.facet s x ≤ L.facet s y ↔ y ≤ x := by
  obtain ⟨w,hw⟩ := exists_gt (s.form X.thick).mass
  rw [← gap_eq_zero, ← (L.trail s y).gap_eq (L.trail s x) hw,
    gap_eq_zero, (L.good s).read_apply_le L.law hw]

theorem facet_inj : Function.Injective (L.facet s (X := X) (i := i)) :=
  fun _ _ e => le_antisymm ((L.facet_le s).mp e.ge) ((L.facet_le s).mp e.le)

theorem facet_sup (x y : L.Cut X i) :
    L.facet s (x ⊔ y) = L.facet s x ⊓ L.facet s y := by
  apply L.facet_eq
  rw [(L.good s).read_sup]
  exact (L.trail s x).inf (L.trail s y)

theorem facet_inf (x y : L.Cut X i) :
    L.facet s (x ⊓ y) = L.facet s x ⊔ L.facet s y := by
  apply L.facet_eq
  rw [(L.good s).read_inf]
  exact (L.trail s x).sup (L.trail s y)

theorem facet_into (m : Y.Starts X) (y : L.Cut Y i) :
    L.facet s (L.base.into m y) = L.facet s y := by
  obtain ⟨w,hw⟩ := exists_gt (s.form X.thick).mass
  have le := (s.form_ae_le ..).mpr m
  apply L.facet_eq
  refine Trail.of_eq ((L.good s).normal _) ((L.trail s y).into le).fits hw ?_
  rw [(L.good s).read_into m hw]
  exact (L.trail s y).eq ((Side.low.mass_mono le).trans_lt hw)

theorem facet_crop (m : Y.Starts X) (x : L.Cut X i) :
    L.facet s ((L.base.crop m).cut x) =
      L.facet s x ⊔ (L.r s).letter c (s.form Y.thick) _ := by
  obtain ⟨w,hw⟩ := exists_gt (s.form X.thick).mass
  have le := (s.form_ae_le ..).mpr m
  have hy := (L.trail s x).crop le
  have k := (Side.low.mass_mono le).trans_lt hw
  apply L.facet_eq
  refine Trail.of_eq ((L.good s).normal _) hy.fits k ?_
  rw [← hy.eq k,(L.good s).read_crop L.law m hw,inf_comm]
  exact ((facts c A).crop_eq' ((L.good s).normal _).read le hw).symm

theorem colen_facet (x : L.Cut X i) :
    (L.facet s x).colen = s.mass (L.base.occ x) := by
  obtain ⟨w,hw⟩ := exists_gt (s.form X.thick).mass
  lift w to NNReal using (s.form X.thick).mass_nonneg.trans hw.le
  rw [← (L.good s).rk_read hw, (L.trail s x).eq hw,
    (L.r s).rk_quill c (by simpa using hw.le) (L.fits s x)]

theorem colen_rk (x : L.Cut X i) : (L.facet X.side x).colen = X.mass * rk x := by
  rw [colen_facet]
  exact (L.law.len_eq x).symm

open Arith.Bundle.Panel in
theorem facet_gap (x y : L.Cut X i) :
    gap (L.facet X.side x) (L.facet X.side y) = X.mass * gap y x := by
  rw [gap_colen, ← L.facet_inf, L.colen_rk, L.colen_rk, gap, mul_sub, inf_comm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
