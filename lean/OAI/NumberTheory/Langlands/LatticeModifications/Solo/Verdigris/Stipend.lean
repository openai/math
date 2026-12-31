module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked

/-!
# Agreement of raw cuts for K

One criterion of agreement at a common level, for
raw cuts (before auxiliary amplification and Gear).
On a high sticker width, agreement with a reference sequence of
raw cuts (representing the contact mask through the donor)
is equivalent to representing the mask oneself.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris

open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I}

section
variable {A B : Seat W}

/-- The annual dual cuts for the pair-contact appointment, before auxiliaries. -/
abbrev Scroll (A : Seat W) (m : entries A I) (s : Sticker I) :=
  ∀ i, W.bg.Cuts S A.sys (s.word m.tray i)

/-- Width wage unit in those coordinates. -/
abbrev wage (A : Seat W) (m : entries A I) (s : Sticker I) (i : I) :=
  (m.scale i).unit (s.mark i) / (W.bg.fuel S).ribbon (s.word m.tray i)

/-- Agreement in common coordinates, in units of the second seat's Era width
wage. -/
def Consensus (U : UFrame I) (C : Coat A B) (m) (n : entries B I) (s)
    (x : Scroll A m s) (y : Scroll B (matchTo m n) s) : Prop :=
  Tendsto (fun i => dist (C.left (x i)) (C.right (y i)) /
    wage B (matchTo m n) s i) U.f (𝓝 0)

end

open ArithmeticShtukas Choreo Stay.Stamp Almanac

variable [VelocityKit.{0}]

section

variable (P : Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ)

abbrev charter (m : entries P.seat I) (s : Sticker I) :
    Placard P.out (θ.dial j).b (fun _ : Log I => t)
      (fun i => s.shipment θ.pair.x θ.pair.y m.tray i.1) :=
  prospectus ..

/-- Foreground achievement, turning the raw subspaces as claimed. -/
def Draws (U : UFrame I) (m) (s : Sticker I) (Ω : Anchor.Plaque S) (x : Scroll P.seat m s) : Prop :=
  (charter P t θ j m s).Earns (timing U) Ω (fun i => P.turn (x i.1))

end

variable [Reamp.{0}] [Serre.Available.{0}]
variable {P : Stay W} {J : Balcony P}
variable {d : Deck U} {m : entries P.seat I} {n : entries J.seat I}
variable {C : Coat P.seat J.seat}
variable {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {θ : Tune P.l a} {j : ℚ}
variable {s : Sticker I} {Ω : Anchor.Plaque S}

section First

variable {r : (P.role d m).sheets}

/-- At the booking, an actual raw subspace earns, for each mask. -/
theorem draws_some (h : P.Booked t θ j U d m r)
    (f : s.Focal (m.station U θ.pair.face))
    (w : (θ.high j).Wide s.fare) (Ω) :
    ∃ x, Draws P t θ j U m s Ω x := by
  obtain ⟨c,g⟩ := h.claim.broker.audited s ⟨w,f⟩
  obtain ⟨x,hx⟩ := h.claim.broker.collects s ⟨w,f⟩ Ω
  refine ⟨x, (g.reads_take ?_).mp hx⟩
  exact .of_forall fun _ => rfl

/-- Legitimacy of the earned-gift test (also independent of the seat).
Here we mean legitimacy with respect to the actual joins, tariff charges
and rank splitting for actual coupons, as in `Redeemed`. -/
theorem redeemed (h : P.Booked t θ j U d m r)
    (f : s.Focal (m.station U θ.pair.face))
    (w : (θ.high j).Wide s.fare) :
    (charter P t θ j m s).Redeemed (timing U) ((P.office t U).bill θ j s.fare) := by
  obtain ⟨c,g⟩ := h.claim.broker.audited s ⟨w,f⟩
  exact g.redeemed

end First

variable {r : (J.stay.role d (matchTo m n)).sheets}

/-- Raw-subspace test at the first seat, against actual achievement at the booking. -/
theorem draws_iff (lit : C.Lit J)
    (h : J.stay.Booked t θ j U d (matchTo m n) r)
    (f : s.Focal ((matchTo m n).station U θ.pair.face))
    (w : (θ.high j).Wide s.fare)
    {y} (hy : Draws J.stay t θ j U (matchTo m n) s Ω y) (x) :
    Draws P t θ j U m s Ω x ↔ Consensus U C m n s x y := by
  obtain ⟨e,L,R⟩ := lit
  obtain ⟨c,g⟩ := h.claim.broker.audited s ⟨w,f⟩
  let D : Diary P.out (θ.dial j).b (fun _ => C.joint.sys)
      (s.shipment θ.pair.x θ.pair.y m.tray) :=
    ⟨Gig.radio (fun _ => e) (fun _ => t),charter P t θ j m s⟩
  have gd : D.Good U (wage J.seat (matchTo m n) s) c ((J.stay.office t U).bill θ j s.fare) :=
    ⟨⟨.of_forall fun _ => Mission.valid_stationary .., g.calib.pos,
      g.calib.charge,g.calib.rate⟩,g.redeemed⟩
  have ry : D.Reads U Ω (fun i => C.right (y i)) :=
    (gd.reads_take (z := fun i => J.turn (y i.1)) (by
      rw [← R]
      exact .of_forall fun _ => rfl)).mpr hy
  exact (gd.reads_take (z := fun i => P.turn (x i.1)) (by
    rw [← L]
    exact .of_forall fun _ => rfl)).symm.trans
      (gd.reads_iff_dist ry (fun i => C.left (x i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
