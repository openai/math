module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Readout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! # Certificate in a box -/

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

abbrev showpiece (l : t.Label G) (X : m.H.Bundle) (A : Box L) (w : ℝ) : R.Bundle :=
  (m.atSlot false l w A.profile).bundle X

/-- Box presentation. -/
def booth (A : Box L) (w : ℝ) :
    SSQ (q.C.tensor (t.S A w)) (showpiece l X A w) :=
  (q.slit (k.box w A)).via _
    ((IsoA.refl _).tensor (k.slots.boxMap_iso A w).iso)

lemma booth_whole (A : Box L) (w) :
    (q.booth A w).obj.Square (q.slit (k.box w A)).obj
      (q.C.obj ◁ₐ l.boxMap A w A.profile) (aid _) :=
  (SSQ.via_iso ..).hom

lemma booth_slot (A : Box L) (hf : l.SlotOK w f) (h : f ≤ A.profile) :
    (q.booth A w).obj.Square (q.slit hf).obj
      (q.C.obj ◁ₐ l.boxMap A w f) (q.res w A.profile f) := by
  have j := (q.booth_whole A w).seq (q.square_res (k.box w A) hf h)
  rwa [Mor.aid_seq, ← wl_seq, k.slots.boxMap_res A ⟨hf,k.box w A,h⟩ le_rfl] at j

private lemma into_booth {Z T : R.C} {r : Sq Z T} {a b}
    (h : r.Square (q.slit (k.box w A)).obj
      (a ≫ₐ q.C.obj ◁ₐ l.boxMap A w A.profile) b) :
    r.Square (q.booth A w).obj a b := by
  let i := (IsoA.refl q.C.obj).tensor (k.slots.boxMap_iso A w).iso
  have h' := h.seq ((q.slit (k.box w A)).via_iso (q.C.tensor (t.S A w)) i).inv
  erw [Mor.seq_assoc, i.hom_inv, IsoA.refl_inv, Mor.seq_aid, Mor.seq_aid] at h'
  exact h'

lemma booth_res (h : B ≤ A) (w) :
    (q.booth A w).obj.Square (q.booth B w).obj
      (q.C.obj ◁ₐ t.res A B w) (q.res w A.profile B.profile) := by
  apply q.into_booth
  rw [← wl_seq, k.slots.res_boxMap (k.box w B) h le_rfl]
  exact q.booth_slot _ _ (Box.profile_mono h)

lemma booth_ev (A : Box L) (hw : 0 ≤ w) :
    (q.roll w).obj.Square (q.booth A w).obj
      (q.C.obj ◁ₐ t.ev A w) (q.ev w A.profile) := by
  apply q.into_booth
  rw [← wl_seq, k.slots.ev_boxMap A (k.box w A) le_rfl hw]
  exact q.square_ev _ hw

lemma booth_rad (A : Box L) (hp : p ∈ t.uses) (h : u ≤ w) :
    (q.booth A u).obj.Square (q.booth A w).obj
      (q.C.obj ◁ₐ t.radS p A u w) (q.rad p u w A.profile) := by
  apply q.into_booth
  have j := (q.booth_whole A u).seq (q.square_rad (k.box u A) hp h)
  rwa [Mor.aid_seq, ← wl_seq, k.slots.boxMap_rad A hp (k.box u A) le_rfl h,
    wl_seq] at j

lemma booth_pull (A : Box L) (w) (x) :
    (q.booth A w).gen.pull ((J w A.profile).g.sub x) =
      slotJet l m.sample A w q.C (q.pre x) := by
  rw [booth, SSQ.via_pull, q.slit_pull]
  change (((q.C.tensor (t.S A w)).map (q.C.tensor (l.slots.slot w A.profile))
      (q.C.obj ◁ₐ l.boxMap A w A.profile)).pull _) = _
  rw [fiberLeft]
  exact k.est.port_pull (p := .slot A) (k.box ..) le_rfl (q.core x)

lemma booth_hi (A : Box L) (w) :
    (q.booth A w).gen.hi = slotJet l m.sample A w q.C (q.pre ⊤) := by
  rw [← q.booth_pull, AF.sub_top, Sq.pull_top]

lemma booth_lo (A : Box L) (w) :
    (q.booth A w).gen.lo = slotJet l m.sample A w q.C (q.pre ⊥) := by
  rw [← q.booth_pull, AF.sub_bot, Sq.pull_bot]

lemma rank (A : Box L) (w) (k : Kit l m) :
    (showpiece l X A w).rank = A.mass * X.rank := by
  rw [← Box.mass_profile (G := G)]
  exact (k.facts (k.box ..)).rank _

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
