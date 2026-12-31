module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.HangarFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film.Spectator.Spectacle

/-!
# Jets

Supposing audience (annual spectator operations) and airborne kites
(kites meeting joint leg/depth tests over Epic), gloss follows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Socket

open scoped Ac

lemma rcyl_power {B : Bench} (s : Socket B) (h : s.eye.Rich) (w : s.eye.Power) (Z)
    {X} (p : Sb (s.eye.eval X)) :
    s.rcyl Z p = w.cyl Z p := by
  obtain ⟨g, rfl⟩ := h.range p
  rw [s.rcyl_range,← Mor.push_top (s.eye.map g), w.cyl_push,w.cyl_top,Mor.push_top]

end OAI.NumberTheory.Langlands.LatticeModifications.Socket

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT Coat Hangar
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable (a : Arena x t s U f D ι)

abbrev showtime (q : x.Reads) :=
  (x.pose a.v q).reel a.j U a.rd

abbrev dais (i : I) : Socket (a.engine.bench i) :=
  a.j.socket (t.here (x.host i)) i

def Audience : Prop :=
  ∀ q i Z, Nonempty (Film.Spectator (s := a.dais i) ((a.showtime q).film i) Z)

variable (β : a.Ballot)

lemma breeze (h : a.Audience) (q) :
    Breeze a.office (a.edict β) (a.showtime q) := by
  intro E r p hr
  let w := fun i => (h q i (E i)).some
  exact ⟨{
    pos := hr
    tendsto := p.tends
    F := fun i => (w i).F
    scales := fun i => (w i).scales
    zip := fun i => (w i).iso
    natural := fun i => (w i).natural
    wash := fun i {_} z => by
      erw [← (a.dais i).rcyl_power (p.full i).rich (p.power i) _ z]
      exact (w i).wash z }⟩

variable [VelocityKit.{0}]
lemma dossier (h : a.Ground) {b c f} (g : Clear (a.edict β) (f : MX a.engine b c)) :
    a.sleeve.guard.OK U f :=
  g.mono fun i g => fun _ _ _ => t.ink_res _ _ _ (h.paper i) _ (g _ _ _)

abbrev Flare (xs ys : Sheet a.engine.N D) (f : MX a.engine xs.box ys.box) :=
  ∀ c : a.Trail,
    Flash a.office (a.edict β) a.kiosk.store (a.showtime c.policy) xs ys f

variable [AddCommGroup D]

lemma flare_iso {xs ys f}
    (h : a.Ground)
    (p : Permit a.office (a.edict β) a.sleeve)
    (t : Ticketed a.office (a.edict β) xs ys f)
    (b : Hoist a.office (a.edict β).st xs ys f)
    (z : a.Flare β xs ys f) (q) :
    ((a.watch q).map xs ys f).IsIso := by
  obtain ⟨e,r⟩ := a.j.guest a.v a.rd U q
  apply p.glare (d := a.kiosk.store) r t b
  intro i
  obtain ⟨c,rfl,rfl⟩ := h.has e i
  exact z c

omit [VelocityKit] in
theorem glossy [CharterLaw] [Knot.Tools] [Rollout.Tools]
    (r : a.Audience)
    (p : Permit a.office (a.edict β) a.sleeve)
    (pad : 0 ≤ a.old.st.pad)
    (k : ∀ q m, BankZone U m → ∀ {b c}, Stamp.Balanced a.old.st b c →
      ∃ w : Kite a.engine b c, Vigil a.office (a.edict β) (a.watch q) m w) :
    a.Gloss β := by
  rintro q ⟨_,_,g,s⟩ rfl rfl ext _ _ h
  exact CharterLaw.polished (o := a.office)
    ⟨p.pilot a.kiosk.store (a.showtime q),pad,
      fun bank => k q _ bank, p.boost a.kiosk.store (a.breeze β r q) g s⟩ ext h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
