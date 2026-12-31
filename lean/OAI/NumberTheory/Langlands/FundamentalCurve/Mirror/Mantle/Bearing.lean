module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glide

/-! Slider lifts in passive sectors. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open scoped Ac Space

set_option autoImplicit false
variable {L : Type} [AddCommGroup L]
variable [Phases]

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}
variable {X Y : C} {s : Sheet S X} {t : Sheet S Y}


namespace Mantle

open CategoryTheory.Langlands

variable [TensorExact C] {d : Type} [Fintype d]

/-- Sector lift. -/
def Drives (a : Mantle (d → ℤ) s) (n : ℤ) (T : Matrix d d ℤ)
    (v : Slider d X) :=
  ∀ i, ∃ w, Traction (a.tile i) n T w ∧ ∀ p q,
    a.valid.exit i ≫ₐ v p q = (s.stripe i).map (w p q) ≫ₐ a.valid.exit i

variable [PhaseLaws] [SpaceTensor N] {n : ℤ} {T : Matrix d d ℤ}

section
omit [Space C]

lemma Pad.drives {Z : N} {a : Mantle (d → ℤ) s} {b : Tile (d → ℤ) Z}
    {w} {c} (h : a.Pad b c) (hw : Traction b n T w) :
    c.Drives n T (fun p q => X ◁ₐ S.amp.map (w p q)) := by
  intro i
  refine ⟨_, hw.onRight (h i), fun p q => ?_⟩
  apply (s.stretch i (s.r.p i) Z).hom_epic.cancel.mp
  erw [←Mor.seq_assoc,←a.valid.exitAmp,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq,
    ←Mor.seq_assoc,←s.stretch_nat,Mor.seq_assoc,←a.valid.exitAmp, AF.map_aid,
    tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq]

lemma Pair.drives {e f : Type} [Fintype e] [Fintype f]
    {i : e → d} {j : f → d} {A B}
    {a : Mantle (e → ℤ) s} {b : Mantle (f → ℤ) t}
    {v w} {c}
    (h : (a.pre (readout i)).Pair (b.pre (readout j)) c) (hr : SplitRate i j T A B)
    (hv : a.Drives n A v) (hw : b.Drives n B w) :
    c.Drives n T (fun p q => v (p ∘ i) (q ∘ i) ⊗ₐ w (p ∘ j) (q ∘ j)) := by
  rintro ⟨k,l⟩
  obtain ⟨_,hk,ek⟩ := hv k
  obtain ⟨_,hl,el⟩ := hw l
  refine ⟨_, hk.pair hr (h k l) hl,fun p q => ?_⟩
  apply (s.joinStripe t k l (s.r.p k) (t.r.p l)).hom_epic.cancel.mp
  erw [←Mor.seq_assoc,←a.valid.exitTensor b.valid,tMap_seq_tMap,
    ek,el,←tMap_seq_tMap,a.valid.exitTensor b.valid,←Mor.seq_assoc,
    s.joinStripe_nat,Mor.seq_assoc]
  rfl

end

variable [Wired S] [SpaceTensor C]
variable [Division] [TorsionData] [UnaryLaws]

omit [SpaceTensor N] in
lemma Drives.glide {a : Mantle (d → ℤ) s} {R} {v} (h : a.Drives n T v)
    (hr : ∀ p, (a.room.ribbon p).Rollback (R p) n) : Glide R T v := by
  choose w hw ew using h
  refine Mosaic.glide hr (fun i => (hw i).map _ (s.linear i)) (fun p q i => ?_)
  apply a.room.split.ext_out
  intro j
  have e : a.room.split.incl j ≫ₐ v p q =
      (s.stripe j).map (w j p q) ≫ₐ a.room.split.incl j := ew ..
  rw [← Mor.seq_assoc,← Mor.seq_assoc _ (a.room.split.proj i)]
  erw [e,Mor.seq_assoc]
  obtain rfl|hne := eq_or_ne j i
  · erw [a.room.split.diag,Mor.seq_aid,Mor.aid_seq]
  · erw [a.room.split.off hne,Mor.seq_zero,Mor.zero_seq]

end Mantle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
