module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jog
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Pennant

/-!
# Parade geometry

Core criteria. A pose has a quake @ one slot together with a palette.
Assume quake 'Ideal' for arithmetic Pose earnings. A Palette condition
is Palette + Poses; the geometric condition is Ideal.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

structure Ideal (q : l.Quake) : Prop where
  legal : q.Legal
  divided : q.Divided
  standard : q.Standard

abbrev Legal (q : l.Quake) (s : Bool) (a : S.clock.Color) :=
  S.clock.Strict (q.shape.order s) a ∧ S.clock.Spread (Real.log p) a

/-- Typical palette for a single chamber. -/
abbrev Palette (q : l.Quake) := Arrayed (Legal q false)

/-- Allows mixing the banks. -/
abbrev Mixed (q : l.Quake) := Arrayed (fun i : Bool × S.clock.Color => Legal q i.1 i.2)

variable {L : Type} {c : ClockData L}

abbrev flag (s : Bool) (a : Col → c.Color) (i : Col) := (s, a i)

abbrev left (a : Col → c.Color) := flag false a

abbrev score (m : Col → Bool × c.Color) : Schedule c where
  side i := (m i).1
  color i := (m i).2
  reference := 0
  score := 0

/-- Pose settings visible on a terrain -/
structure Poses (q : l.Quake) (j : ℕ) (m : Col → Bool × S.clock.Color)
    {y} (t : Terrain l y) : Prop where
  quake : t.venue.quake j = q
  sched : t.sched = score m

/-- Compatibility of settings. -/
structure Hop (J : S.Jog)
    (q : l.Quake) (f : Face) (m : Col → Bool × S.clock.Color)
    (q' : l.Quake) (g : Face) (n : Col → Bool × S.clock.Color) : Prop where
  subset : f ⊆ g
  links : J.Links q q'
  color i : i ∈ f → J.Color p (m i).1 (m i).2 (n i).1 (n i).2


variable {q q' : l.Quake} {a b : Col → S.clock.Color} {m n : Col → Bool × S.clock.Color}
  {j : ℕ} {f g : Face}
  {y y' : ℕ → S.QuakeShape} {t : Terrain l y} {u : Terrain l y'}

theorem Palette.mixed (pa : Palette q j f a) : Mixed q j f (left a) :=
  ⟨pa.slots, pa.column⟩

theorem poses (q : l.Quake) (j : ℕ) (m : Col → Bool × S.clock.Color) :
    ∃ y, ∃ t : Terrain l y, Poses q j m t :=
  ⟨fun _ => q.shape, ⟨(score m).color, (score m).side, ⟨fun _ => q.tag⟩⟩, rfl, rfl⟩

theorem Mixed.fits (pa : Mixed q j f m) (I : Ideal q) (P : Poses q j m t) :
    Terrain.Fits f t := by
  have e {s} (hs : s ∈ f.slots) : t.venue.quake s = q :=
    (Finset.mem_singleton.mp (pa.slots ▸ hs)) ▸ P.quake
  refine ⟨⟨fun s hs => e hs ▸ I.legal, fun s hs => e hs ▸ I.standard, ?_⟩,
    fun s hs => e hs ▸ I.legal.orders,
    fun s hs => e hs ▸ I.divided⟩
  intro i hi
  change Legal (t.venue.quake i.1) (t.sched.side i) (t.sched.color i)
  rw [pa.index hi, P.quake, P.sched]
  exact pa.column i hi

theorem Hop.runs {J} (h : Hop J q f m q' g n) (P : Poses q j m t) (P' : Poses q' j n u) :
    J.Runs f t u j where
  links := P.quake ▸ P'.quake ▸ h.links
  color i hi _ := by
    change J.Color p (t.sched.side i) (t.sched.color i) (u.sched.side i) (u.sched.color i)
    rw [P.sched,P'.sched]
    exact h.color i hi

theorem Keeps.hop (h : Keeps f m g n) (q : l.Quake) : Hop .still q f m q g n where
  subset := h.subset
  links := rfl
  color i hi := by rw [h.agree i hi]; exact ⟨rfl,rfl⟩

theorem Keeps.lefts (h : Keeps f a g b) : Keeps f (left a) g (left b) :=
  ⟨h.subset, fun i hi => Prod.ext rfl (h.agree i hi)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
