module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Coeff
public import OAI.NumberTheory.Langlands.ResolutionSSQ
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-! # Presenting an object -/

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

/-- Presentation in a wire. -/
structure Cert (k : Kit l m) (X : m.H.Bundle) where
  wire : R.N
  base : SSQ ((wc m).bundle wire) X

namespace Cert

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)

abbrev C : R.Bundle := R.ofN q.wire

def here : SSQ q.C ((down m).bundle X) :=
  q.base.based (down m).toBasedAddMap

/-- Preimage in ambient of a horizontal cut. -/
def pre (u : X.Cut) : q.C.Cut :=
  (down m).cut (q.base.gen.pull u)

lemma here_pull (u) :
    q.here.gen.pull ((down m).g.sub u) = q.pre u :=
  q.base.based_pull (down m).toBasedAddMap u

lemma here_hi : q.here.gen.hi = q.pre ⊤ :=
  q.base.based_hi (down m).toBasedAddMap

lemma here_lo : q.here.gen.lo = q.pre ⊥ :=
  q.base.based_lo (down m).toBasedAddMap

lemma pre_mono : Monotone q.pre :=
  fun _ _ h => (Mor.push_mono _ ((down m).g.sub_mono (q.base.gen.pull_mono h)))

lemma pre_inf (u v) : q.pre (u ⊓ v) = q.pre u ⊓ q.pre v := by
  rw [← q.here_pull, ← q.here_pull, ← q.here_pull,
    (down m).exactG.sub_inf, Sq.pull_inf]

lemma core (u) : m.sample.Core q.C (q.pre u) :=
  k.hor.core _

lemma rat_down (k : Kit l m) {u} (hu : X.Rational u) :
    ((down m).bundle X).Rational ((down m).g.sub u) := by
  rw [← Bundle.d_ne_bot]
  exact (k.hor.cutExact X u).trans_ne (Bundle.d_ne_bot.mpr hu)

lemma code {u} (hu : X.Rational u) : m.sample.Code q.C (q.pre u) :=
  ⟨q.core u, by rw [← q.here_pull, q.here.rat_pull]; exact rat_down (k := k) hu⟩

lemma neutral : q.C.Neutral := q.wire.2

variable {w : ℝ} {f : Profile G}

/-- Slot presentation. -/
def slit (hf : l.SlotOK w f) :
    SSQ (q.C.tensor (l.slots.slot w f)) ((J w f).bundle X) :=
  q.base.based (k.slotBased hf)

lemma slit_pull (hf : l.SlotOK w f) (u) :
    (q.slit hf).gen.pull ((J w f).g.sub u) = l.seedJet m.sample w f q.C (q.pre u) :=
  (q.base.based_pull (k.slotBased hf) u).trans (k.slot_cut hf _)

lemma slit_hi (hf : l.SlotOK w f) :
    (q.slit hf).gen.hi = l.seedJet m.sample w f q.C (q.pre ⊤) :=
  (q.base.based_hi (k.slotBased hf)).trans (k.slot_cut hf _)

lemma slit_lo (hf : l.SlotOK w f) :
    (q.slit hf).gen.lo = l.seedJet m.sample w f q.C (q.pre ⊥) :=
  (q.base.based_lo (k.slotBased hf)).trans (k.slot_cut hf _)

/-- Arrow via wire arrow (e.g. a projection). -/
def Square (r : Cert k Y) (a : Mor q.wire r.wire) (b : Mor X.obj Y.obj) : Prop :=
  q.base.obj.Square r.base.obj (m.H.obj.map ((wc m).map a)) b

variable {q} {r : Cert k Y} {a : Mor q.wire r.wire} {b : Mor X.obj Y.obj}

lemma Square.here (h : q.Square r a b) :
    q.here.obj.Square r.here.obj (R.nObj.map a) ((down m).c.map b) :=
  Sq.Square.based (down m).toBasedAddMap h

lemma Square.slit (h : q.Square r a b) (hf : l.SlotOK w f) :
    (q.slit hf).obj.Square (r.slit hf).obj
      (R.nObj.map a ▷ₐ (l.slots.slot w f).obj) ((J w f).c.map b) :=
  Sq.Square.based (k.slotBased hf) h

lemma exists_cert (k : Kit l m) (X : m.H.Bundle) : Nonempty (Cert k X) := by
  obtain ⟨C,h⟩ := k.hor.generates.interval X.form
  obtain ⟨M,i,p,hi,hp⟩ := (((wc m).bundle C).interval_iff X).mp h
  exact ⟨⟨C,M,i,p,hi,hp⟩⟩

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
