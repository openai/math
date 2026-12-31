module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Hush.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Whisper
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Reload
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine.Rampart
import OAI.NumberTheory.Langlands.LatticeModifications.Spots

/-!
# Proof of Hush policy

We use Legacy (via Whisper) at the given width and aperture.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall Moray Filigree Fort

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

section

variable {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

private theorem can_null (M : Magazine g) (coin : M.D.A.D.Coin M.lot)
    {G : Face} {z : g.Tags} {paint v}
    (zero : S.clock.span (S.clock.bleed (paint v)) = 0)
    (n : ℕ+) (t : M.money.Trade M.D.A M.cachet n) :
    let q := g.solo z
    let d := q.dial (g.solo_sound z) G paint
    let Q := (M.D.A.alcove d).q
    ∃ X, ∃ e : (Q X).E, M.Prices n X e.val ∧ (Q X).L v = 0 := by
  intro q d Q
  obtain ⟨X, a, h⟩ := t.issue coin
  have day := M.k.day X
  obtain ⟨e, rfl⟩ := (Costs.full_of_rows day.good day.rows.some).range_eCost (t.eff h)
  refine ⟨X, e, h, ?_⟩
  change X.farm.special.hrz (d.width v) = 0
  have w : d.width v = 0 := by
    funext j
    refine (q.dial_width ..).trans ?_
    rw [zero]
    rfl
  rw [w, map_zero]

end

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] {W : Palace S} [W.Installed] [Desk W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  [Palm.LegacyLaw] [XP.Service] [BookLaw] [Teller.AngleLaw] [HaveLocale]

theorem hush_of (p : Port W D r c)
    (en : ∀ A, (p A).warrant.tape.Mailbox (W.fleet A.p) (c.emblem A.l))
    (ft : ∀ A, Fortified D c (p A).warrant) : Hush W D r where
  sage {P g M G j K v o a} viable sub clear ha m H h x zero := by
    have deck := viable.duty.actDeck_terminal sub clear.toCove.ne h
    have box := en P.toDonor
    let z := beta g
    let shot := box.stop h P.t (P.terminal P.pol)
    choose sh good using (box.roster (boothHours h)).ground.shade
    have pos : Positioned g shot z G j sh :=
      ⟨by unfold frame UFrame.bindConst; infer_instance, box.booth_range h,
       ⟨_, viable.fits, deck.under, deck.ok, fun _ => rfl⟩, deck.covers, clear.slots, clear.pins,
       clear.valid.ordinary, .of_forall good⟩
    have fuel := (p P.toDonor).ignition.fuel
    obtain ⟨n, -, cut, k, ok⟩ := fuel.issuer clear.valid.ordinary 0
    obtain ⟨s, al⟩ := clear.valid.ready v
    obtain ⟨A, lt, hi⟩ := exists_between ha.2
    have st := stocked clear fuel cut ok al hi
    have cp := st.canPawn (ft P.toDonor) rfl pos ha.1 lt
    refine cp.silent (v := x) (fun n => ?_) m
    exact can_null (cache M k v s) ⟨v.clopen_coin _, v.fixed_coin _⟩
      (paint := P.t.sched.paint G) (z := z) zero n (st.trade n)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
