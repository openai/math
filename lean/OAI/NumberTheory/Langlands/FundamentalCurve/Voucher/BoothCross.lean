module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Booth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cuff
public import OAI.NumberTheory.Langlands.SSQWin

/-! # Crossings on raw boxes -/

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

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable {a b : ℝ} {j : ℤ}
local notation "v" => P.place p
local notation "D" => P.reduce p a b

def cross (p) (A B : Box L) (w a b) :
    Mor (P.reduce p a b (showpiece l X A w).obj) (P.reduce p a b (showpiece l X B w).obj) :=
  ((q.booth A w).win (P.place p) a b).send ((q.booth B w).win (P.place p) a b)
    ((P.place p).link a b q.C (t.cross p A B w a b))

lemma link_slot (hp : p ∈ t.uses) (h : Cross p j A B a b) (w) (x) :
    ((v).link a b q.C (t.cross p A B w a b)).push
        (P.sp p a b (q.C.tensor (t.S A w)) (slotJet l m.sample A w q.C (q.pre x))) =
      P.sp p a b (q.C.tensor (t.S B w)) (slotJet l m.sample B w q.C (q.pre x)) := by
  have e := k.spec.slot_cross w hp h (q.core x)
  unfold Specialization.spTensor at e
  rw [Place.link, Mor.seq_push, Mor.seq_push, Place.linkIso, e, ← Mor.seq_push,
    IsoA.hom_inv, Mor.aid_push]

lemma cross_square (hp : p ∈ t.uses) (h : Cross p j A B a b) (w) :
    ((q.booth A w).win v a b).Square ((q.booth B w).win v a b)
      ((v).link a b q.C (t.cross p A B w a b)) (q.cross p A B w a b) := by
  apply Sq.square_send
  have := k.tape.places.spec hp
  constructor
  · rw [← SSQ.sp_lo _ (P.spec p), ← SSQ.sp_lo _ (P.spec p), booth_lo, booth_lo]
    exact (q.link_slot hp h ..).le
  · rw [← SSQ.sp_hi _ (P.spec p), ← SSQ.sp_hi _ (P.spec p), booth_hi, booth_hi]
    exact (q.link_slot hp h ..).le

lemma cross_ev (hp : p ∈ t.uses) (h : Cross p j A B a b) (hw : 0 ≤ w) :
    (D).map (q.ev w A.profile) ≫ₐ q.cross p A B w a b = (D).map (q.ev w B.profile) := by
  refine (((q.booth_ev A hw).win v a b).seq (q.cross_square hp h w)).uniq
    ((q.booth_ev B hw).win v a b) ?_
  rw [← Place.link_map, ← Place.link_seq, k.tape.ev_cross hp h hw, Place.link_map]

lemma cross_rad (hp : p ∈ t.uses) (h : Cross p j A B a b)
    {p'} (hp' : p' ∈ t.uses) (hu : u ≤ w) :
    (D).map (q.rad p' u w A.profile) ≫ₐ q.cross p A B w a b =
      q.cross p A B u a b ≫ₐ (D).map (q.rad p' u w B.profile) := by
  refine (((q.booth_rad A hp' hu).win v a b).seq (q.cross_square hp h w)).uniq
    ((q.cross_square hp h u).seq ((q.booth_rad B hp' hu).win v a b)) ?_
  rw [← Place.link_map, ← Place.link_map, ← Place.link_seq, ← Place.link_seq,
    k.tape.radS_cross hp hp' h hu]

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
