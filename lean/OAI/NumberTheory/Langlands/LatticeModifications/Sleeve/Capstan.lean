module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Copper
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Caller
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Live.OpenChest
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.OpenSlot
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Cashed

/-!
# Base Invoice transducer: wheel High plate earns from button stages
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

open LongBridge Pillar

variable [Serre.Available.{0}] {L : Lamps M} {D : Type}
    {dial : WheelDial v.wharf.st.U L}

variable (b : Booth D dial x y) (p : Duo x y v)

abbrev dialRate {U : UFrame I} {dial : WheelDial U L} (b : Booth D dial x y) (a : Bracket x y) : Plate L := (b.chest a).vault false

/-- Button fee transfer on pairs of open brackets.
Only yaw increments need be specified; widths and placement dates governed
by open margins independently. -/
def EarnRate (a : x.P.Yaw) (d : y.P.Yaw) {Z} (z : Button M Z) :=
  ∀ ⦃h : ℚ⦄, 0 < h →
  ∀ ⦃s t : Bracket x y⦄, s.Open p h → t.Open p h →
    t.left.yaw = s.left.yaw + a → t.right.yaw = s.right.yaw + d →
    ∀ ⦃u v' A B m⦄, OrdMark v.wharf.st u A m → OrdMark v.wharf.st v' B m →
      (∀ᶠ i in v.wharf.st.U.f, CatWords (A i) (Z i) (B i)) →
      Takes (dialRate b s) (dialRate b t) (knob z) v.wharf.st A B m

structure Capstan (cx : Caller x L) (cy : Caller y L) : Prop where
  full : ∀ i, (L i).Full
  live ⦃h : ℚ⦄ : 0 < h → ∀ s : Bracket x y, s.Open p h → (b.chest s).Live
  trusted ⦃h : ℚ⦄ : 0 < h → ∀ s : Bracket x y, s.Open p h → Trusted v.wharf.st (dialRate b s) s.box
  left {w a Z} {z : Button M Z} : x.edict.head.live w a → cx.win w a z → EarnRate b p a 0 z
  right {w a Z} {z : Button M Z} : y.edict.head.live w a → cy.win w a z → EarnRate b p 0 a z

section

variable {q : PIT.Station I} {d : WheelDial q.U L} {X Y : Batch M.N}
    {a : Chest D d X} {c : Chest D d Y}

omit [Serre.Available] in
private lemma forms (r : ∃ t : Receipts M X, Receipts.Valid q.U t) :
    Receipts.Valid q.U (Office.forms M X) := by
  obtain ⟨t,ht⟩ := r
  filter_upwards [ht] with i h j
  exact Classical.epsilon_spec (p := fun r : Slip M i => r.Valid (word ((X i).term j)))
    ⟨t i j,h j⟩

private lemma low_rate (h : a.Live) :
    a.vault.cut q.U X true = (d.τ d.W _).push (a.vault.cut q.U X false) := by
  rw [← h.stable.high]
  exact h.stable.low.symm

lemma earns_of_high {f : Tape M X Y}
    (ha : a.Live) (hc : c.Live)
    (x : ∃ t : Receipts M X, Receipts.Valid q.U t)
    (y : ∃ t : Receipts M Y, Receipts.Valid q.U t)
    (h : f.Sends q (a.vault false) (c.vault false)) :
    a.Earns c f := by
  have hi : (wireMap q.U L f).push (a.vault.cut q.U X false) ≤ c.vault.cut q.U Y false :=
    (f.sends_iff_air ..).mp h _ _ (forms x) (forms y)
  rintro (_|_)
  · exact hi
  · rw [low_rate ha,low_rate hc, ← Mor.seq_push, d.natural, Mor.seq_push]
    exact Mor.push_mono _ hi

end

namespace Capstan

open Cuisine
variable [GeneralizedBooleanAlgebra D] {cx : Caller x L} {cy : Caller y L} {b p}
    (C : Capstan b p cx cy) (Ω : D)

include C

lemma settles : Settles (b.bourse Ω) p := by
  intro N h pos a e open_ pays dia k
  exact cashed (fun u => (b.chest (a u)).vault) e
    (fun u => (C.live pos _ (open_ u)).good) pays dia k

variable [Payroll.SingleLaw] {n : ℕ}
    {Ym : Fin n → I → Tokens} {G : Battery M}

private lemma sends {f : ∀ j, StepOp (Ym j) G} {z : ∀ j, Button M (Ym j)}
    {t : Seat x y}
    (play : Plays v.wharf.st f z) (ped : RankOne M v.wharf.st.U G)
    (win : ∀ j, EarnRate b p t.a t.b (z j)) :
    SendsTick (b.bourse Ω) p t f := by
  intro h pos q q' g g' hop A B m E c slot next j cat
  have s := slot.opened g
  have s' := next.opened g'
  apply earns_of_high (C.live pos _ s) (C.live pos _ s') slot.postage next.postage
  exact takes_stride C.full
    (spun_takes C.full play
      (win j pos s s' hop.astep hop.bstep slot.lit.toOrdMark next.lit.toOrdMark cat))
    ped slot next cat (C.trusted pos _ s) (C.trusted pos _ s')

lemma invoice (ufx : v.wharf.st.U = x.wharf.st.U)
    (ufy : v.wharf.st.U = y.wharf.st.U) :
    Invoice (b.bourse Ω) p cx.schedule cy.schedule where
  bills := C.settles Ω
  left := by
    intro N A E f w a k
    obtain ⟨_,live,_,z,play,win⟩ := k.authorized
    refine C.sends Ω (z := z) ?_ ?_ (fun j => C.left live (win j))
    · unfold Plays; rw [ufx]; exact play
    · rw [ufx]; exact k.setup.rank
  right := by
    intro N A E f w a k
    obtain ⟨_,live,_,z,play,win⟩ := k.authorized
    refine C.sends Ω (z := z) ?_ ?_ (fun j => C.right live (win j))
    · unfold Plays; rw [ufy]; exact play
    · rw [ufy]; exact k.setup.rank
