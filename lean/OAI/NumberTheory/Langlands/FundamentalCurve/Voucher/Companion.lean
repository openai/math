module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Readout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ.SwapSSQ
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! # Spectators and slot arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

open CategoryTheory.Langlands

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)
variable (D : R.N)
variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

@[instance_reducible]
def companion : Cert k (X.tensor ((wc m).bundle D)) :=
  ⟨q.wire ⊗ₒ D, q.base.partner D⟩

lemma companion_here :
    (q.companion D).here.obj.IsoSquare (q.here.right (R.ofN D)).obj (.refl _)
      ((down m).valid_mover.iso X.obj D).iso :=
  q.base.partner_basedT D (down m).toBasedTMap

lemma companion_hi :
    (q.companion D).pre ⊤ = (tRight (R.ofN D).gen).sub (q.pre ⊤) := by
  have h := (q.companion_here D).gen.hi
  change (((q.C.tensor (R.ofN D)).map (q.C.tensor (R.ofN D)) (aid _)).push _) = _ at h
  rw [Bundle.map_aid, Mor.aid_push, SSQ.right_hi, here_hi, here_hi] at h
  exact h

lemma companion_lo :
    (q.companion D).pre ⊥ = (tRight (R.ofN D).gen).sub (q.pre ⊥) := by
  have h := (q.companion_here D).gen.lo
  change (((q.C.tensor (R.ofN D)).map (q.C.tensor (R.ofN D)) (aid _)).push _) = _ at h
  rw [Bundle.map_aid, Mor.aid_push, SSQ.right_lo, here_lo, here_lo] at h
  exact h

lemma companion_den :
    Nonempty (IsoA (q.companion D).here.den.obj (q.here.den.tensor (R.ofN D)).obj) := by
  have j := (q.companion_here D).lo
  rw [IsoA.refl_hom, Mor.aid_push] at j
  let r := (q.companion D).here
  let s := q.here.right (R.ofN D)
  have h := R.exact_right (R.ofN D).obj q.here.short
  refine ⟨(r.short.monic.seq r.sat.monic).iso (h.monic.seq s.sat.monic)
    ((r.lo_eq r.short).symm.trans (j.trans (s.lo_eq h)))⟩

lemma companion_err [DeviationAPI] (w) :
    (q.companion D).err w ≤ (R.ofN D).rank * q.err w := by
  unfold err
  obtain ⟨e⟩ := q.companion_den D
  rw [Bundle.dNeg_iso _ (q.here.den.tensor (R.ofN D)) e]
  have h := q.here.den.dNeg_tensor_le (R.ofN D) (-w) 0
  have h0 : (R.ofN D).dNeg 0 = 0 :=
    le_antisymm ((Bundle.dNeg_le_dAbs _ _).trans_eq
      ((R.ofN D).neutral_iff_dAbs.mp D.2)) (Bundle.dNeg_nonneg _ _)
  rwa [add_zero, h0, mul_zero, add_zero] at h

lemma companion_slit (hf : l.SlotOK w f) :
    ((q.companion D).slit hf).obj.Square ((q.slit hf).right (R.ofN D)).obj
      (tSwapRight q.C.obj (R.ofN D).obj (l.slots.slot w f).obj).hom
      ((m.slotMover false l w f).app X.obj D) := by
  apply (q.base.partner_bow D (k.slotBased hf) (k.facts hf).mover.toValid _ _).hom
  rw [k.plays hf]
  congr 2
  change aid _ ▷ₐ _ ≫ₐ _ = _
  rw [tMap_aid,Mor.aid_seq]
  rfl

omit [R.Ambient] in
lemma swap_post {A B C C' : R.C} (f : Mor C C') :
    (A ⊗ₒ B) ◁ₐ f ≫ₐ (tSwapRight A B C').hom =
      (tSwapRight A B C).hom ≫ₐ (A ◁ₐ f) ▷ₐ B := by
  simpa only [tMap_aid] using tSwapRight_nat (aid A) (aid B) f

lemma companion_res (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) :
    (q.companion D).res w f g ≫ₐ (m.slotMover false l w g).app X.obj D =
      (m.slotMover false l w f).app X.obj D ≫ₐ q.res w f g ▷ₐ (R.ofN D).obj :=
  (((q.companion D).square_res hf hg h).seq (q.companion_slit D hg)).uniq
    ((q.companion_slit D hf).seq ((q.square_res hf hg h).right _)) (swap_post _)

lemma companion_rad (hf : l.SlotOK u f) (hp : p ∈ t.uses) (h : u ≤ w) :
    (q.companion D).rad p u w f ≫ₐ (m.slotMover false l w f).app X.obj D =
      (m.slotMover false l u f).app X.obj D ≫ₐ q.rad p u w f ▷ₐ (R.ofN D).obj :=
  (((q.companion D).square_rad hf hp h).seq (q.companion_slit D _)).uniq
    ((q.companion_slit D hf).seq ((q.square_rad hf hp h).right _)) (swap_post _)

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
