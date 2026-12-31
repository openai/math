module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stamp.Dossier
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Postscript

/-!
# From slate readings to the laws at every model

With a static dossier supplied:
apply Auction for the OpenWall criterion and do assay-energy integration.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open AG Wall
open scoped Flume

/-- Static information at a threshold (independent of trials and arithmetic). -/
structure Statics [Flume] (w : Piece l) (n : ℕ) : Prop where
  backdrop : Backdrop w n
  dossiers (d : Stamp w) (H : d.Header) :
    d.CanPrint H guild n → ∃ e : d.A.Epoch, e.ledger = d.book ∧ d.Dossier H e

namespace Stamp

namespace Dossier

variable {d : Stamp w} {H : d.Header} {e : d.A.Epoch} {a : Trial w}
  {Ω : Type} [MeasurableSpace Ω] {x : Assay a.Pose Ω}
  (v : d.Dossier H e) (h : Reads a x)
include v h

lemma read (X : d.Rig) (hx : H.On X.cell) :
    (d.slate H e X hx a).Read x :=
  h.prices _ (v.licensed X a hx)

variable (X : d.Rig) (hx : H.On X.cell)

include hx in
lemma absolute (r) : x.Upper a.U.f r w.volume := by
  rw [d.gross H X hx e]
  exact (v.read h X hx).absolute r

lemma printed : d.Printed H X hx e.ledger a x where
  calibrated := v.calibrated X
  repr := v.repr X a
  bounded := d.bounded e X
  honest := e.paid.honest X
  degree := d.degree H X hx e
  forecast r c := Column.Report.story {
    honest := e.paid.honest X
    sign := w.sigma_pos.le
    bounded := (v.licensed X a hx).bounded
    nonneg := (v.read h X hx).nonneg r
    relative := (v.read h X hx).relative r
    rank := by
      intro i j u _ ok
      refine (v.read h X hx).rank r i j u (v.auction X c _ _ _ ?_)
      rw [map_add, Campaign.Statute.flat_cl, add_zero, Campaign.Statute.flat, neg_div,
        neg_smul, ← sub_eq_add_neg]
      exact ok }

end Dossier
end Stamp

namespace Statics

variable [Flume]

theorem laws {Ω : Type} [MeasurableSpace Ω] {n} (v : Statics w n)
    {a : Trial w} {x : Assay a.Pose Ω} (h : Reads a x) :
    Laws w guild n Stamp.book a x where
  sound := h.sound
  absolute := by
    obtain ⟨d, k, fit⟩ := v.backdrop.covers.stamp n
    obtain ⟨H, ok⟩ := v.backdrop.covers.header d k.ge fit
    have can : d.CanPrint H guild n := ⟨k.ge, fit, ok⟩
    obtain ⟨X, hx, _⟩ := v.backdrop.covers.rig d H can 0
    obtain ⟨_, _, dos⟩ := v.dossiers d H can
    exact dos.absolute h X hx
  printed d H can X hx := by
    obtain ⟨_, eq, dos⟩ := v.dossiers d H can
    rw [← eq]
    exact dos.printed h X hx

open ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B T R}

theorem register {m : Threshold} (v : Statics w (w.floor m))
    (h : ∀ (a : Trial w) t τ, a.Lengthy τ → Reads a (a.assay f t τ)) : Register w f m where
  backdrop := v.backdrop
  pressure a t τ long := v.laws (h a t τ long)

end Statics
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
