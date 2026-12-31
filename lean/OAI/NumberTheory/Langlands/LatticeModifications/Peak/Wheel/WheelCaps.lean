module

import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel.WheelLamps
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Receipts

/-!
# Annual caps and Wheel wrappers

On the Year from an appointment, a cap height can vary with the outer
index. Vacancy and receipt independence through that height are cheap:
indeed the errors are negligible on Wheel layers, on which the height
(and area scale) are fixed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel

open PIT Supply Filter Pillar Wall
open scoped Topology Ac

variable {I : Type} {R : Turret} {s : Station I} {M : Machine I}
variable {L : Lamps M} {q : ℚ} {n : R.T → ℕ} {a : Areas R}

theorem light [Bakery.Receipts] (h : Aboard s L) (l : q < s.pad) :
    Light (withPad R s q) (scaled a L) (n ∘ Prod.fst) := by
  intro w A m b _ r v
  constructor <;> apply scarce <;>
    filter_upwards [mark h.toAdjusted l b, auth v] with t e f <;>
    have k := Bakery.Receipts.vacant h _ _ _ e.1 e.2 _ f
  · exact k.1
  · exact k.2

theorem compare [Bakery.Receipts] (h : Aboard s L) (l : q < s.pad)
    {x A m} (b : Mark (withPad R s q) x A m) {r u : ∀ y, Slip (R.machine M) y}
    (hr : Auth (withPad R s q) A r) (hu : Auth (withPad R s q) A u)
    {P : Plate (scaled a L)} (p : ∀ᶠ t in R.U.f, Squeeze s x x (plate P t) (plate P t)) :
    Scarce (withPad R s q) (scaled a L) (n ∘ Prod.fst) m
      (fun i => (P.signed i (A i) (r i)).defect (P.signed i (A i) (u i))) := by
  apply scarce
  filter_upwards [mark h.toAdjusted l b,auth hr,auth hu,p] with t e f g k
  have d := Bakery.Receipts.compare h _ _ _ e.1 e.2 _ _ f g _ k
  simp only [signed] at d
  exact d

variable {r : Roster} {S : Wall.Shape r} {v : Arena S M} {P : v.Envelope L} {k : v.Pick}

/-- Area for one selector. Rescaling by this yields `P.lamp k`. -/
abbrev cell (P : v.Envelope L) (k : v.Pick) : Areas v.turret where
  area t := P.area t (k t)
  pos _ := P.pos ..

theorem capped [Bakery.Receipts] (h : Aboard v.wheel L) (l : 1 < v.wheel.pad)
    {d : Arena.Month P k} (g : d.Valid) : d.q.Capped := by
  intro j b u e
  obtain ⟨n,f⟩ := g.deep j b u e
  refine ⟨n ∘ Prod.fst, light (a:=cell P k) h l, fun A m p _ => f A m p, ?_⟩
  intro w A m p _ _ r t hr ht
  exact compare (a:=cell P k) h l p hr ht (P:=d.q.plate j b) (g.layer j b u e w w)

/-- Layerwise positive squeeze for an individual picker plate. -/
def Banded (Q : Plate (P.lamp k)) :=
  ∀ x y, ∀ᶠ t in v.U.f,
    Squeeze v.wheel x y (P.layer Q t) (P.layer Q t)

theorem banded {d : Arena.Month P k} (g : d.Valid) {j b}
    (u : d.q.active j) (e : d.O.Valid b) : Banded (d.q.plate j b) :=
  g.layer j b u e

variable {Q : Plate (P.lamp k)} {Y : v.Years → Tokens} {c : Coins v.machine Y}

theorem picker_vacant (P : v.Envelope L) (k : v.Pick)
    (u : ∀ᶠ t in v.U.f, Vacant v.wheel L (coin c t)) :
    Vacant (withPad v.turret v.wheel q) (P.lamp k) c :=
  vacant (a:=cell P k) u

theorem aboard (h : Aboard s L) (g : 0 ≤ q) :
    Aboard (withPad R s q) (plain R L) :=
  aboard_aux h g (Station.refills_steps (stock h.stock) (.of_forall fun _ _ => id)
    (fun _ => Turret.buffered_out))

variable [OpenWater] (h : Aboard v.wheel L) (l : q < v.wheel.pad)
include h l

theorem Banded.tight (p : Banded Q) (x y) :
    Tight (withPad v.turret v.wheel q) x y Q Q :=
  Wheel.tight (a:=cell P k) h.pad l ((p x y).mono fun _ => h.sail.tight)

theorem Banded.protect (p : Banded Q) (x) :
    Protected (withPad v.turret v.wheel q)
      (fleet.provider (withPad v.turret v.wheel q) v.machine) x Q :=
  Wheel.protect (a:=cell P k) h.toAdjusted l ((p x x).mono fun _ => h.sail.protectedCut)

theorem Banded.cover (p : Banded Q)
    (d : ∀ᶠ t in v.U.f, Allowed v.wheel.U v.wheel.K v.F (Y ∘ Prod.mk t))
    (r : ∀ᶠ t in v.U.f, RoleSpare v.wheel.U (Y ∘ Prod.mk t))
    (w : ∀ᶠ t in v.U.f, Approaches v.wheel.U v.F (fun i => (Y (t,i)).width) 0)
    (u : ∀ᶠ t in v.U.f, Vacant v.wheel L (coin c t)) (x) :
    Covered (withPad v.turret v.wheel q) x Q c := by
  apply covered (a:=cell P k) h.toAdjusted l
  filter_upwards [d,r,w,u,p x x] with _ D R W U k
  exact h.sail.coversVacant _ D R W U _ _ k

theorem picker_anchor (P : v.Envelope L) (k : v.Pick) (g : 0 ≤ q) :
    Anchor (withPad v.turret v.wheel q) (P.lamp k)
      (fleet.provider (withPad v.turret v.wheel q) v.machine) :=
  anchor (a:=cell P k) l h.sail.anchor (aboard h g).sail.anchor

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel
