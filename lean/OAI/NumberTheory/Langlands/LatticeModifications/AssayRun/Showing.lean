module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Inspect
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
Inspect at actual warranted places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Filter _root_.Topology Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Lander

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
    {B : Backdrop} [QLinear B.N]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {H : Fleet B.rates p} {w : m.Warranty s l H}
    {I : Type} {f : Face} {T : I → Terrain l y} {t : Terrain l y}

private lemma inspectTray (auth : w.tape.Auth H)
    (u : UFrame I) (pool : Badges) (r : I → (m.script S).Record) :
    let L : Loupe I := ⟨u, pool, Tape.filmZoom r⟩
    L.Calibrated f →
    Terrain.Season u f T →
    (∀ᶠ j in u.f, (r j).Sound ∧ pool ⊆ (r j).tray.badges) →
    L.Exam (w.plate.film.patch T).agenda (fun j => (r j).plan) →
    Inspected m.outpost L f T (fun j => (r j).plan) := by
  intro L cal sea snd ex
  have : u.CI := cal.ci
  refine ⟨cal, sea, ?_⟩
  intro t ft cl A sub ne
  have paid := auth.paid (m := r) (e := fun _ => 1)
    cl ft sea.fits (cal.on sub) ne
    (snd.mono fun _ h => ⟨h.1, sub.trans h.2, zero_lt_one⟩)
    (fun _ s => ex _ (s.trans sub))
  rw [← w.fuel] at paid
  refine ⟨cal, cl, ft, sub, ne, paid.vol, (Terrain.prize_iff _ _).mpr ⟨?_, ?_⟩⟩
  · exact Ordinary.Fits.of_tendsto (.of_forall fun _ => Terrain.unit_pos ..) paid.vol
  · intro n ε he
    filter_upwards [paid.catches n ε he] with j h
    rintro _ ⟨v,hv,rfl⟩
    revert hv; revert v
    rw [Badges.forget_withZoom]
    exact h

variable {U : UFrame I}

/-- Inspect any approved campaign under a mask, at every good limit.
Even simultaneous positive words in one era of changing years.
No booking requirement. -/
theorem inspectActual (auth : w.tape.Auth H)
    {d : Deck U} {q : I → (m.script S).Plan}
    (hd : d.Under f)
    (ok : Agenda.OK (w.plate.film.patch T).agenda d q)
    (winter : Terrain.Season.In f T d.epoch) :
    ∀ᶠ i in U.f, Inspected m.outpost (design d i) f T q := by
  let r := (w.plate.film.patch T).write d q
  filter_upwards [calibrated hd, winter, exam hd.valid hd.nonempty ok,
    d.epoch.eventually_iff.mp ok.on, hd.valid.badges_frozen] with i c sea ex hs hf
  apply inspectTray auth (design d i).frame (d.tray i).badges r c sea _ ex
  filter_upwards [hs,hf] with j s b
  exact ⟨⟨hd.valid.tray_names j, s⟩, b.symm.subset⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
