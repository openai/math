module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage

/-!
# Joint epoch activation

Given the `Session` inputs, prove the registry obligation for the timing
assay of geometric jets.
Invocation for eventual days: `../Day/RegistryClosure`.

Fix an appointment as in `Registry.apply`: a foyer (`s`), the
brace, sufficiently low positive rate, order live at that rate, and
frame with marked words `A`. The inputs compose as follows.

* On most epochs the medal promises tickets, both at the reference
  parameters (1,0) and at (twice our rate, our order). We can transfer
  the resulting live-at-double-rate bound to **each** reference ticket
  in those epochs: the word pins the forgetful badges.
* Thus at positive order we can run the `Glimmer` test for any gallery
  program. We get `Flash` credentials, and the length-realization and
  jet-approximation estimates in `Spark`.
* At positive order: **given** the horizontal cuts and credentials,
  one per piece (`Paid`), `Relay` guarantees
  the jet assay (`Glows`) for the specialization
  of the joint cut, using also `Clinic` and the `Tide` from that very
  `Glimmer` test.
* At zero order the joint cut is bottom by convention; the assay then
  (besides `OpenYear`) only needs rank tending to zero (in units).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open KH Supply PIT Moray Wall Filigree Inspector Solo Observance Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {I ι : Type} [Fintype ι]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pulp W} {s : Foyer P I} {j : ℕ}
  {g : Rise P.l Unit}
  {b q : ℚ} {x : Qty} {A : I → Tokens} {n : I → Supply.Marker}
  {R : ι → Province P.l} {u : ∀ i, Gallery (R i)}

/-- Assembly inputs. -/
structure Session (D : Daylight S) (r : Reservoir) (c : Census) (s : Foyer P I) : Prop where
  bright : P.out.Bright P.l D
  fuel : Moray.Fuel D r c P.out P.l
  clinic : Clinic P.out D (c.emblem P.l)
  glimmer : Glimmer P.out P.l D r c
  relay : Relay P.out P.l
  medal {j : ℕ} {x : Qty} {A : I → Tokens} {n : I → Supply.Marker} :
    (s.theatre j).SetUp → Pad.Broad s.station x A n → (s.theatre j).Medal x A n

namespace Session

omit [Serre.Available] in
private lemma hours {a : District g} {k}
    (p : (s.theatre j).EchoEarned a b A k) :
    Hours (o := P.out) s.deck P.t j b (glyph s.deck A) a k where
  balanced := p.balanced
  earns C hc i := by
    have h := p.lit C hc i
    obtain ⟨u, hu⟩ := p.supply _ h
    exact ⟨u, hu, p.sated.upper _ ⟨_, h, hu⟩⟩

variable (e : Session D r c s)

include e in
private lemma tickets (m : (s.theatre j).Medal x A n)
    (live : XP.Live s.G (q / 2) x b) (p : 0 < q) (yaw : 0 < b) :
    ∀ᶠ i in s.U.f, ∀ B z,
      Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0 (glyph s.deck A) B z →
        let y := stayDose (o := P.out) s.deck P.t i B z
        XP.Live s.G q B.width b ∧ y.cap.Valid y.U := by
  refine (m.tickets live (half_pos p) (half_lt_self p)).mono ?_
  intro i t B z u
  constructor
  · -- Same word ⇒ same forgetful badges; transfer the live bound.
    obtain ⟨k, h, h'⟩ := (u.eqn.and t.eqn).exists
    have eq := congrArg Sigils.forget (h.symm.trans h')
    rw [Badges.forget_withZoom, Badges.forget_withZoom] at eq
    exact eq.symm ▸ t.live
  · have := t.ci yaw
    have fits : Terrain.Fits s.G P.t := m.setup.final.mono m.setup.sub
    exact e.bright.valid ((fits.legal.climate (.of_forall fun _ => rfl)).valid u.on)

open scoped Ac

private lemma glows_zero (year : OpenYear s.deck s.G 1 0 (glyph s.deck A))
    {k : ι → Dispatch P.out S I}
    (bot : ∀ l, k l = ⊥) (h : ℝ) :
    Glows P.out s.deck P.t s.G j 0 (glyph s.deck A) R u h
      (fun i a => genRed h (Finset.univ.sup fun m => k m i a)) where
  yaw := le_rfl
  year := year
  zero _ := by
    simp only [bot, Pi.bot_apply, Finset.sup_bot, genRed_bot, rk_bot, zero_div]
    exact tendsto_const_nhds
  lit := fun pos => False.elim ((lt_irrefl _) pos)

end Session

open scoped Ac in
theorem Session.solve
    (sessions : ∀ {P : Pulp W} {I : Type} (s : Foyer P I), Session D r c s) :
    Registry W D r c where
  apply := by
    intro P I ι _ s K j g bare M v o a brace rate x b apos hbare hM live A T n fr
    let q := rate * 2
    have hq := mul_pos apos zero_lt_two
    have scale (v : ℚ) (h : rate < v) : q ≤ 4 * v := by dsimp [q]; linarith
    have slack : XP.Live s.G (q / 2) x b := by simpa [q] using live
    have e := sessions s
    have setup : (s.theatre j).SetUp := (play brace).held brace.gate.toCove
    have m := e.medal setup fr.toBroad
    have booking : s.Booked j x A n := ⟨m, XP.live_zero (half_pos one_pos) live.white⟩
    have tide (u : Foyer.Program c a) (p : 0 < b) :=
      e.glimmer.tide e.fuel brace.gate (fun i => (brace.clear i).valid)
        brace.disjoint brace.toll (fun i => (u i).shows)
        p booking.year hq (scale _ hbare) (fun i => scale _ (hM i))
        (e.tickets m slack hq p)
    refine ⟨booking, fun p u => ⟨(tide u p).2, (tide u p).1.spark⟩, ?_⟩
    intro k paid u d _
    have eq : s.mist d (Finset.univ.sup k) = fun i w =>
        genRed (Cloud.normalize d) (Finset.univ.sup fun m => k m i w) := by
      funext i w
      simp only [Foyer.mist, Finset.sup_apply]
    rw [eq]
    rcases live.nonneg.eq_or_lt with eq|p
    · subst b
      exact Session.glows_zero booking.year (paid.zero rfl) _
    exact e.relay.glow e.clinic (tide u p).1
      (fun i => Session.hours (paid.piece p i)) _ (Cloud.normalize d).2

end OAI.NumberTheory.Langlands.LatticeModifications.Union
