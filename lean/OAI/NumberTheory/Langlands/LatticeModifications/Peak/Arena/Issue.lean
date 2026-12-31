module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft

/-!
# Appointment: joint issuers

Per-mask authorization of steps in positive directions and casting
solutions on a positive aperture.

* `Stock` is annual: it is enough to issue on eligible words. It
  requires markers, allowed below the gate. Its guarantee on
  used words (voucher) is for *frame* words at the declared width;
  epochs need not have precisely this width.
* `Hero` is for a casting pulse entering through a cut at aperture
  yaw (no vertical fee), following a trim which loses negligible
  `ν` at the pick. We ask this only at strictly positive apertures;
  it should not require any pressure law at vanishing aperture.
  In passive terms: earns at a marked root.


-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

/-- Declared joint direction. Fixed rational aperture, interior. -/
structure Dawn (v : Arena S B) where
  w : Qty
  j : ℚ
  f : v.m.Q.Yaw
  support : v.F.supports w
  pos : v.m.Q.cone.Pos (qr (v.m.tag ((v.F.pack w, j), f)))

namespace Dawn
variable (d : Dawn v)
def aperture : v.turret.Aperture := (Sway.const _ d.j).drift

/-- A word they should issue. Marker may be low.
Only requesting widths exactly d.w and markers in batch zero. -/
structure Token (i : I) (A : Tokens) : Prop where
  valid : A ⊆ (v.wheel.K i).tokens
  fits : A.Fits v.F
  plain : A.Plain
  struck : (v.wheel.K i).Struck v.F 0 A
  width : A.width = d.w
end Dawn

/-- Mint buttons for a joint step. Chosen independently for each mask.
Always rank 1 (can use zero column as needed). -/
structure Stock (v : Arena S B) where
  spark (d : Dawn v) (y : v.Years) (m : v.turret.M y.1) (A : Tokens) : Spigot (B.V y.2 A)
  rank (d y m A) : (B.bench y.2).rank (spark d y m A).carrier = 1

namespace Month
variable (h : Month P k)

/-- The voucher is tested on the station with its width pad. Request
the eventual-equality spelling. -/
def Earn (s : Stock v) :=
  ∀ (d : Dawn v) (Y : v.Years → Tokens) (x : Button v.machine Y),
    v.st.trim Y →
    (∀ᶠ y in v.st.U.f, d.Token y.2 (Y y) ∧ x y = s.spark d y (k y.1) (Y y)) →
    h.q.Voucher x h.O.native d.aperture
      (h.q.shape (v.st.here d.w, d.aperture)) (h.fee d.f)

open scoped Ac

/-- Any reader of a negligible shave at a climbing fee earns. Rank
one batteries float. -/
structure Hero : Prop where
  floats : ∀ᶠ y in v.st.U.f, ∀ E, (B.bench y.2).rank E = 1 → (h.q.G y).Floats E
  reads (w : Qty) (a : Sway v.U) :
    v.head.live w (v.m.climb a) →
    let high := h.q.plate a.drift 0
    let p := P.lamp k
    ∀ (Y : v.Years → Tokens) (m : v.Years → Marker), OrdMark v.st w Y m →
    ∀ t : ∀ y : v.Years, Shave (B.V y.2 (Y y)),
      (∀ᶠ y in v.st.U.f, (B.bench y.2).rank (t y).aux = 1 ∧
        (t y).valid (p y) (high y (Y y))) →
      Tendsto (fun y => (t y).loss (p y) (high y (Y y)) / v.st.unit m y) v.st.U.f (𝓝 0) →
      ∀ x : Button v.machine Y,
        (∀ᶠ y in v.st.U.f, (h.q.G y).Reads (t y).aux (t y).trim (x y)) →
        h.q.Earns x a.drift 0
end Month

structure Appointment.Issued (a : Appointment P) : Prop where
  hero (k : v.Pick) : (a.month k).Hero
  earn : ∃ s, ∀ k, (a.month k).Earn s

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
