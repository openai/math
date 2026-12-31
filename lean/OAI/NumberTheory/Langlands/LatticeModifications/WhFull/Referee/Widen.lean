module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Monotonicity under palette enlargement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}

open Bursary

variable {s : Station I} {y : Qty} {b : Bool} {m : I → Marker}
variable {F H : Face} {A : I → Tokens}


lemma white_widen (h : F.White y) (sub : F ⊆ H) (slots : F.slots = H.slots) :
    H.White y :=
  ⟨h.supports.mono sub, h.nonneg, fun _ i => h.positive _ (slots.symm ▸ i)⟩

lemma allowed_widen {U : UFrame I} {K : I → Kit}
    (h : Allowed U K F A) (sub : F ⊆ H) :
    Allowed U K H A :=
  ⟨h.valid, h.fits.mono fun _ i => i.enlarge sub⟩

lemma gate_widen {i} (h : s.Gate i) (slots : s.F.slots = H.slots)
    (d : I → Tokens → Prop) :
    Station.Gate {s with F := H, starts := d} i := by
  intro e
  apply h
  have : s.F.slots.Nonempty := slots.symm ▸ H.slots_nonempty e
  obtain ⟨_, ha⟩ := this
  obtain ⟨c,hc,_⟩ := Finset.mem_image.mp ha
  exact ⟨c,hc⟩

lemma Warm.widen {a : Batch M.N} (h : Warm s b y m a) (sub : s.F ⊆ H) (slots : s.F.slots = H.slots)
    (d : I → Tokens → Prop) :
    Warm {s with F := H, starts := d} b y m a where
  allowed := allowed_widen h.allowed sub
  terms := h.terms.mono fun i hi j =>
    ⟨(hi j).1, (hi j).2.1.mono sub, (hi j).2.2⟩
  slots := h.slots.mono fun _ hi => hi.trans slots
  widths := h.widths
  positive r hr := by
    obtain ⟨k,a₁,a₂⟩ := h.positive r (slots.symm ▸ hr)
    exact ⟨k,sub a₁,a₂⟩
  mass := h.mass
  white := white_widen h.white sub slots
  gate := h.gate.mono fun _ i => gate_widen i slots d
  spare := h.spare
  strict := h.strict

lemma gentle_widen (h : Gentle s y m A) (sub : s.F ⊆ H) (slots : s.F.slots = H.slots)
    (d : I → Tokens → Prop) :
    Gentle {s with F := H, starts := d} y m A where
  white := white_widen h.white sub slots
  current := h.current.mono fun _ i => i.mono sub
  nonneg := h.nonneg
  tendsto := h.tendsto
  allowed := allowed_widen h.allowed sub
  spare := h.spare
  marked := h.marked.mono fun _ i => ⟨i.1,i.2.trans slots⟩
  gate := h.gate.mono fun _ i => gate_widen i slots d

lemma tender_widen (h : Tender s A) (sub : s.F ⊆ H)
    (d : I → Tokens → Prop) :
    Tender {s with F := H, starts := d} A :=
  ⟨allowed_widen h.allowed sub, h.spare, h.width.enlarge sub⟩

lemma mark_widen (h : Mark s y A m) (sub : s.F ⊆ H) (slots : s.F.slots = H.slots)
    (d : I → Tokens → Prop) :
    Mark {s with F := H, starts := d} y A m where
  white := white_widen h.white sub slots
  width := ⟨h.width.supports.mono sub, h.width.current.mono (fun _ i => i.mono sub),
    h.width.le, h.width.upper⟩
  allowed := allowed_widen h.allowed sub
  marked := h.marked.mono fun _ i => ⟨i.1,i.2.trans slots⟩
  gate := h.gate.mono fun _ i => gate_widen i slots d
  trim := h.trim

lemma ordMark_widen (h : OrdMark s y A m) (sub : s.F ⊆ H) (slots : s.F.slots = H.slots)
    (d : I → Tokens → Prop) :
    OrdMark {s with F := H, starts := d} y A m :=
  ⟨mark_widen h.toMark sub slots d, h.plain⟩

/-- A renewal also works for the smaller palette. -/
lemma renewal_narrow {d : I → Tokens → Prop} {p : Lamps M} {P Q : Plate p}
    (h : Renewal {s with F := H, starts := d} y P Q) (sub : s.F ⊆ H) (slots : s.F.slots = H.slots) :
    Renewal s y P Q where
  strict a := h.strict (gentle_widen a sub slots d)
  pays g a t f := h.pays g (gentle_widen a sub slots d)
    (tender_widen t sub d) ⟨f.disj, f.before⟩
  bump g a t f e k := h.bump g (gentle_widen a sub slots d)
    (tender_widen t sub d) ⟨f.disj, f.before⟩ e (ordMark_widen k sub slots d)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee
