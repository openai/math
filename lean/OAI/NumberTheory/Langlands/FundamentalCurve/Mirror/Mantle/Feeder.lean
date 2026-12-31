module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle.Bearing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Rollback.CarryDown

/-! Feed tapes from passive stripes to mantles. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}


variable [Phases] [Division] [TorsionData] [UnaryLaws]

namespace Mantle

open CategoryTheory.Langlands

variable {L : Type} [AddCommGroup L]
variable [TensorExact C] [SpaceTensor C] [Wired S]

lemma feed (a : Mantle L s) (i x d u) :
    ((a.tile i).roll x d u).Carry (a.room.curve x d u) (s.stripe i) (a.valid.exit i) := by
  rw [← Mor.aid_seq (a.valid.exit i)]
  exact ((a.tile i).carry (s.linear i) x d u).after
    (fun _ hf => Tape.incl_collect hf)

lemma feed_solo (a : Mantle L s) (i x d u) :
    ((a.tile i).solo.curve x d u).Carry (a.room.curve x d u)
      (s.stripe i) (a.valid.exit i) := by
  refine (a.feed i x d u).has fun y => ?_
  have e : (a.tile i).solo.split.proj () = aid _ := rfl
  simpa only [e,Mor.aid_apply] using! (a.tile i).solo.proj (((a.tile i).solo.curve x d u).read_mem y) ()


variable [Measured N] [LengthComplete N] [AerialLaw] [PhaseLaws]
variable {d : Type} [Fintype d] [DecidableEq d] {n : ℤ} [NeZero n]

lemma Drives.pick {a : Mantle (d → ℤ) s} (ha : a.Iso) {v} {R : (d → ℤ) → Ribbon X}
    (h : a.Drives n 1 v) (hr : ∀ p, (a.room.ribbon p).Rollback (R p) n)
    (i : s.ι) :
    ∃ (b : (d → ℤ) → Ribbon (s.r.p i)), ∃ w, Aerial b ∧ Glide b 1 w ∧
        ∀ p d u, ((b p).tape d u).Carry ((R p).tape d u) (s.stripe i) (a.valid.exit i) := by
  obtain ⟨w, hw,-⟩ := h i
  obtain ⟨b,hb,bv⟩ := AerialLaw.descend (a:=(a.tile i).solo) (fun _ => ha i) n
  exact ⟨b,w,bv,
    Mosaic.glide hb (w:=fun _ => w) (fun _ => hw) (fun x y _ =>
      (Mor.seq_aid (w x y)).trans (Mor.aid_seq _).symm),
    fun p => Ribbon.Rollback.carry (hb p) (hr p) (s.linear i) (a.feed_solo i p)⟩

end Mantle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
