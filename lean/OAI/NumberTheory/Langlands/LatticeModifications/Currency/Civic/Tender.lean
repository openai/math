module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Festival

/-!
# Tendering small money

These are the horizontal appointments we ask for. We might also ask for disjointness
from a pocket; see Billing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open DG Emission Supply PIT Stereo Pair Illum Exchange Borealis Permafrost
open scoped Ac

set_option autoImplicit false

variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]

theorem Label.pays_iso {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {E : Ac.{0}} {t : Tax R A} {f : AF A E}
    {a b : A} (y : Label t f b) {i : Mor a b} (hi : i.IsIso) :
    ∃ z : Label t f a, z.Pays y i := by
  let v := (f.map_isIso hi).iso
  refine ⟨⟨y.wire, y.twist.trans v.symm⟩, aid _, ?_⟩
  change (y.twist.hom ≫ₐ v.inv) ≫ₐ v.hom =
    f.map (t.map (aid y.wire)) ≫ₐ _
  rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, AF.map_aid, AF.map_aid, Mor.aid_seq]

section
variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {E : Ac.{0}} {v : Hall.{0} A}

structure Stickers (d : Desk v) (t : Tax R A) (F : AF A E) where
  label (s : d.Slot) : Label t F (v.wire (d.idx s))
  pays (c : d.Idx) : PaysEdges (d.card c).m (fun p => label (.inl ⟨c, p⟩))

end

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U} {π : T.Pulse}
variable {x : T.X e} {y : T.Y e} {u : T.XP e π}

/-- Ordinary tender, including the bare versions of paid slots. -/
structure Contract (F : Festival x y u) (t : Tax R (f.A U)) (β : Pair.Bank R) where
  X : Stickers F.xDesk t (f.see U)
  Y : Stickers F.yDesk t (f.see U)
  bare (s : F.uDesk.Slot) :
    Label t (f.see U) (x.hall.wire (free x u (F.uDesk.idx s)))
  rx : (U.store fun _ => f.T).Region
  ry : (U.store fun _ => f.T).Region
  apart : Disjoint rx ry
  xSupport s : e.toEcho.d.Supports rx (X.label s).twist.hom
  ySupport s : e.toEcho.d.Supports ry (Y.label s).twist.hom
  bareSupport s : e.toEcho.d.Supports rx (bare s).twist.hom
  money j i ω : Imports x y β _ _ (Y.label j) (X.label i) ω
  round j i ω : Imports x y β _ _ (Y.label j) (bare i) ω

variable {F : Festival x y u} {t : Tax R (f.A U)} {β : Pair.Bank R}

/-- Paid tender: endorse each card and pay for the extra slots as well. -/
structure Contract.Endorsed (k : Contract F t β) : Prop where
  main (c : F.uDesk.Idx) :
    Endorses x u (F.uDesk.card c).m (fun p => k.bare (.inl ⟨c, p⟩))
  extra (i : F.uDesk.Extra) :
    ∃ z : Label t (f.see U) (u.hall.wire (F.uDesk.extra i)),
      z.Pays (k.bare (.inr i)) (slip x u (F.uDesk.extra i)).incl

theorem Contract.Endorsed.stickers {k : Contract F t β} (h : k.Endorsed) :
    ∃ d : Stickers F.uDesk t (f.see U), ∀ i,
      (d.label i).Pays (k.bare i) (slip x u (F.uDesk.idx i)).incl := by
  choose a b c using h.main
  choose e f using h.extra
  refine ⟨⟨Sum.rec (fun p => a p.1 p.2) e, c⟩, ?_⟩
  rintro (p | i)
  · exact b p.1 p.2
  · exact f i

/-- Endorsements on cards suffice; the extra XP slots are at yaw zero. -/
theorem Contract.endorsed {H : T.Sky} (h : H.Issued) {u : T.XP e H.x} {F : Festival x y u}
    (k : Contract F t β)
    (cards : ∀ c : F.uDesk.Idx,
      Endorses x u (F.uDesk.card c).m (fun p => k.bare (.inl ⟨c, p⟩))) :
    k.Endorsed := by
  refine ⟨cards, fun i => Label.pays_iso _ ?_⟩
  rw [Slip.incl_eq]
  exact ((h.nightX.wax u.finder).iso _ u.lens (F.uDesk.extra i) (F.glint.fee _)).seq
    (IsoA.hom_isIso _)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
