module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.KiteMill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Windlass

/-!
# Core engine, open water

Deliverables via the positive law. In particular, squeezing enables
proving preservation *and* detection through kite switches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I}

/-- Conditions for a minted coin of fee approaching zero. -/
structure Floater (s : Station I) {Y} (g : Coins M Y) : Prop where
  allowed : Allowed s.U s.K s.F Y
  approaches : Approaches s.U s.F (fun i => (Y i).width) 0
  mint : ∀ᶠ i in s.U.f, Mint M i (Y i) (g i)

/-- Engine at positive lamps. -/
structure OpenSea (s : Station I) (p : Lamps M) (B : Kite.Provider M) : Prop where
  anchor : Anchor s p B
  vacant {Y} (g : Coins M Y) : Floater s g → Vacant s p g
  tight {x y : Qty} {P Q : Plate p} :
    Squeeze s x y P Q → Tight s x y P Q
  protectedCut {x : Qty} {P : Plate p} :
    Squeeze s x x P P → Protected s B x P
  ward {D ι : Type} [AddCommGroup D] (d : Duplex p D) (h : Heading D ι) :
    h.Valid s.F → d.Rates s h → d.Stretch s →
    Ward s d h B
  paidBlank {D ι : Type} [AddCommGroup D] (o : Office M D)
      (eq : o.lamp = p) (h : Heading D ι) :
    h.Valid s.F → o.duo.Rates s h → o.duo.Strict s →
      ∀ {fee Y} (g : Pulse M Y), FreePulse s fee Y → Vacant s p (Pulse.coin g o.toViewer) →
        (o.orders s s.Open h).Pulses s.U fee g
  basisApproval {D ι : Type} [AddCommGroup D] (o : Office M D)
      (eq : o.lamp = p) (h : Heading D ι) :
    h.Valid s.F → o.duo.Regular s h →
      basis s h o ≤ o.orders s s.Open h
  coversVacant {Y} (g : Coins M Y) :
    Allowed s.U s.K s.F Y → RoleSpare s.U Y →
    Approaches s.U s.F (fun i => (Y i).width) 0 →
    Vacant s p g → ∀ x (P : Plate p), Squeeze s x x P P → Covered s x P g
  coversPatrol {Y} (g : Coins M Y) :
    Allowed s.U s.K s.F Y → RoleSpare s.U Y →
    Approaches s.U s.F (fun i => (Y i).width) 0 →
    Patrol s (RoleSpare s.U) p g →
    ∀ x (P : Plate p), Squeeze s x x P P → Covered s x P g
  peer {D ι : Type} [AddCommGroup D] (d : Duplex p D) (h : Heading D ι) :
    s.pad = 0 → h.Valid s.F → d.Rates s h → d.Strict s →
    Duplex.Peer s d h
  glide {a b : Batch M.N} {x y m c} {f : Tape M a b} :
    s.F.White x → Moment s a x y m c → Moment s b x y m c → f.Glides s.U →
      f.Neutral s p ∧ ∀ P : Plate p, Squeeze s x x P P → f.Fills s P P
  horizontal : HorizontalLaw s M

def Kite.Mill.Standard (f : Kite.Mill) :=
  ∀ {I} {M : Machine I} {s : Station I} {p : Lamps M},
    Aboard s p → OpenSea s p (f.provider s M)

class OpenWater : Prop where
  works : ∃ f : Kite.Mill, f.Standard

def fleet [OpenWater] : Kite.Mill :=
  OpenWater.works.choose

theorem Aboard.sail [OpenWater] {s : Station I} {p : Lamps M} (h : Aboard s p) :
    OpenSea s p (fleet.provider s M) :=
  OpenWater.works.choose_spec h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
