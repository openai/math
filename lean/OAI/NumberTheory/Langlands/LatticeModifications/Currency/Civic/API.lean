module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued.Frame

/-!
# The width theorem

On Era issuance:

* Choose width controls; choose even the mesh (such as dyadic).
* Request **one tour**. Replies exist; **any** reply gives the paid
  part of the festival ready: including anchors, and coverage for
  the XP slots including the extra slots of the glint.
* Finish with ordinary **street** requests. E.g., with an X-desk
  for a buyer, request one stride through all the desk slots plus
  all glint slots. Replies exist, etc.; this takes care of X
  coverage. If needed, use a street in Y as well.

This theorem gives the **layout** for sparse horizontal appointments;
the criteria for appointment (and for use with a buyer), and further
theorems, are elsewhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open DG Emission Supply PIT Stereo Pair Illum Exchange Borealis Permafrost
open scoped Ac

set_option autoImplicit false

/-! ## Paid requests for a festival

`Tour` specifies
* one request at yaw zero (glint)
* finitely many requests for paid cards along the payment direction.

Replies must furnish the respective duet and tracks. Replies always
exist. But a successful tour will work with **any** such replies:
anchors, fitted glint, coverage of the paid slots.
-/

section

structure Tour {F : Face} {p : Cuisine.Tide.Bay F} {a : ℚ}
    (c : Course p a) (d : ℕ) where
  star : Stride c.m d
  high : ℚ
  ride : Stride c.m d
  short : star.span < c.ε
  tiny : ride.span < c.ε
  list : Finset (Launch c d)

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U}

variable {c : Course T.R T.a} {H : T.Sky}

structure Reply (u : T.XP e H.x) (t : Tour c (T.F.light T.s)) where
  duet : Duet f U T.F T.recd T.c H.x.k T.a (T.F.light T.s) c.w 0 (t.star.b • c.v)
  track (i : t.list) : Track u.O (T.F.light T.s) i.val.x i.val.y (t.ride.b • c.v) t.ride.b

variable (h : H.Issued)

include h in
lemma sound : T.R.Sound := (Cuisine.strait_avenue h.sound).side

include h in
lemma tour_reply (u : T.XP e H.x) (t : Tour c (T.F.light T.s)) :
    Nonempty (Reply (H := H) u t) :=
  ⟨⟨(h.nightX.duet (c.wide (sound h)).1.supports (c.interior.smul t.star.pos).white _).some,
    fun i => (h.nightX.routes.tracks i.val.ok.aim.wide.1.supports (c.live t.ride.pos)).some⟩⟩

variable (x : T.X e) {u : T.XP e H.x} {t : Tour c (T.F.light T.s)}

namespace Reply

variable (r : Reply u t)

include h in
lemma allowed {w z} (p : Cuisine.Aim T.R.Wide T.R T.a w z) : u.allows w z :=
  ⟨p.live (sound h) h.aperture, p⟩

include h in
lemma safe (i : t.list) : (r.track i).SafeOn u.scope t.ride.plate :=
  ((r.track i).safe h.nightX.routes u.isOpen (allowed h i.val.ok.aim)
    (c.live t.ride.pos)).on _

abbrev glint :=
  let wt := c.wide (sound h)
  h.coin x u ⟨wt.1, wt⟩ (allowed h (c.aim (sound h) h.aperture))
    (c.interior.smul t.star.pos).white r.duet t.star.plate t.high

abbrev paid : Cabinet u.hall where
  Idx := ↥t.list
  card i := card u.mount u.lens u.isOpen _ (r.safe h i)

abbrev desk := (r.paid h).desk (r.glint h x).tile'

abbrev festival {y : T.Y e} (base : Desk x.hall) (other : Desk y.hall) :
    Festival x y u :=
  ⟨r.glint h x, base, other, r.paid h⟩

structure Good : Prop where
  covered : (r.desk h x).Covered
  fits : (r.glint h x).Fits
  anchors : Anchors u (Pair.Batch.unit '' Set.range (r.desk h x).idx)

end Reply

end

/-! ## Coverage request in one ordinary slot

Request tracks starting at the existing slots, for one common
stride in a prescribed direction.
-/

section

variable {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {F : Face} {r : f.records I} {e : Spool f U}
variable {mode : Seal.Mode} {wide : Qty → Prop}
variable (x : Bare e F r mode wide)
  (s : Desk x.hall)
  (v : Qty) {m : Mesh} {d : ℕ} (q : Stride m d)

/-- Reply: one ordinary track per slot. -/
structure Street where
  track (i : s.Slot) : Track x.O d (s.idx i).w 0 (q.b • v) 0

namespace Street

variable {x s v q} (k : Street x s v q)

def Safe : Prop :=
  ∀ i, (k.track i).SafeOn x.scope q.plate

abbrev cabinet (ok : k.Safe) : Cabinet x.hall where
  Idx := s.Slot
  card i := card x.mount x.lens x.isOpen (k.track i).toBeamlet (ok i)

end Street

/-- Replies exist and any reply gives coverage. -/
structure Ready : Prop where
  exists_reply : Nonempty (Street x s v q)
  safe (k : Street x s v q) : k.Safe
  covered (k : Street x s v q) :
    (s.expand (k.cabinet (safe k))).Covered

end

section

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U}

variable {H : T.Sky}

structure Width (h : H.Issued) : Prop where
  tour {e : Spool f U} (x : T.X e) (u : T.XP e H.x) (c : Course T.R T.a) :
    ∃ t : Tour c (T.F.light T.s), ∀ r : Reply u t, r.Good h x
  streetX {e : Spool f U} (x : T.X e) (s : Desk x.hall) (m : Mesh) {v} (p : Interior T.F v) :
    ∃ q : Stride m (T.F.light T.s), Ready x s v q
  streetY {e : Spool f U} (y : T.Y e) (s : Desk y.hall) (m : Mesh) {v} (p : Interior T.G v) :
    ∃ q : Stride m (T.G.light T.s), Ready y s v q

variable {h : H.Issued} {x : T.X e} {u : T.XP e H.x} {c : Course T.R T.a}
  {t : Tour c (T.F.light T.s)} {r : Reply u t} {s : Desk x.hall}
  {m : Mesh} {q : Stride m (T.F.light T.s)} {v : Qty}

/-- Putting them together. This makes a valid festival whenever the Y
desk is covered. -/
lemma Reply.Good.fair (g : r.Good h x)
    (a : Ready x (s.plus (r.glint h x).tile) v q)
    (k : Street x (s.plus (r.glint h x).tile) v q)
    {y : T.Y e} (other : Desk y.hall) :
    (r.festival h x (s.expand (k.cabinet (a.safe k))) other).Fair :=
  ⟨a.covered k, g.covered, g.fits, g.anchors⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
