module
public import OAI.NumberTheory.Langlands.Chinaware
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Soot

/-!
# The wheel

Which operators in the Hall voucher the motion of the reader in a
Trail? Answered here for D. We work with the raw annual condition
via `ReadsD`. Thus we cover square actions capacious enough for both
theories of clearance:

* Entrywise clearance of graded motions;
* Direct clearance of lifts of maps on the gear.

For the former we use `Spindle` on a special wheel (`mech`), and
conveniently `Scripted` certifies it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office

open scoped Ac

variable {I D : Type} {M : Machine I} {o : Office M D} {s : Station I}
variable [Serre.Available.{0}] {p : Coat.Paper M.R} {d : p.Storage}
variable {x y : Sheet M.N D} {f : MX M x.box y.box}

/-- No need to check the guard if the gear motion is known visible by
other means. -/
lemma Tight.of_visible (hx : o.Tight s x) (hy : o.Tight s y)
    (h : (o.lease s).pass false x y f)
    (v : ((o.kiosk s d).sleeve x).base.Visible p ((o.kiosk s d).sleeve y).base
      (o.ridgeMap s x y f)) :
    (o.kiosk s d).License x y f := by
  have a : (o.ridgeSq s x).Carries (o.ridgeSq s y) (o.ridgeMap s x y f) := by
    constructor
    · rw [ridge_lo, ridge_lo]
      exact hx.cliff hy f false h true
    · rw [ridge_hi, ridge_hi]
      exact hx.cliff hy f false h false
  exact ⟨a.map, a.square, v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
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
variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail)

abbrev Wheel (p q : Batch a.engine.N) :=
  ∀ i, Mor (c.loft i (p i)) (c.loft i (q i))

variable {p q : Batch a.engine.N}

abbrev roll (u : c.Wheel p q) : Mor (c.kiln p) (c.kiln q) :=
  c.furnace.thread u

/-- The annual wheel from graded operators. -/
def mech (g : c.Scripts p q) : c.Wheel p q :=
  fun i => (c.foam i).action _ (g i)

/-- The wheel carries evidence of a D graded motion. -/
def Spindle (g : MX a.engine p q) (u : c.Wheel p q) : Prop :=
  ∀ᶠ i in U.f, (c.ash i (p i)).ReadsD (c.ash i (q i)) (a.office.map g i) (u i)

variable {c}

lemma Scripted.spindle {g : MX a.engine p q} {m : c.Scripts p q} (h : c.Scripted g m) :
    c.Spindle g (c.mech m) :=
  h.mono fun _ w => w.reads

lemma Spindle.play {g : MX a.engine p q} {u : c.Wheel p q} (h : c.Spindle g u) :
    ∀ᶠ i in U.f, ∃ d, (a.sleeve.ink i).ok d ∧ (c.firing.film i).sp d = u i ∧
      (a.tusk p i).Fits (a.tusk q i) d (a.office.map g i) := by
  apply h.mono
  intro i s
  obtain ⟨d,ok,fit⟩ := s
  exact ⟨d, ok.ok, ok.eq, fit⟩

/-- A gear actuation law for all packets. -/
lemma Spindle.gear {g : MX a.engine p q} {u : c.Wheel p q} (h : c.Spindle g u) :
    (a.tusk p).Visible a.sleeve (a.tusk q) (a.tuskMap g) ∧
    (c.heartwood p).Square (c.heartwood q) (c.roll u) (c.bisqueMap g) :=
  (a.tusk p).play c.firing (a.tusk q) (a.office.map g) u h.play

section Charge
variable {x y : Sheet a.engine.N D} {g : MX a.engine x.box y.box} {u : c.Wheel x.box y.box}

/-- The square law, given a kiosk license. -/
lemma Spindle.turn (h : c.Spindle g u) (license : a.kiosk.License x y g) :
    (c.mulberry x).Square (c.mulberry y) (c.roll u) (c.displayCase.map (c.left.map x y g)) := by
  have go := license.play c.firing u
  exact go h.play

/-- The square law also works for a leased motion at a valuable pair.
No glaze matching required. -/
lemma Spindle.leased (h : c.Spindle g u)
    (v : a.Vitrified)
    (hx : Valuable a.old.st a.old.head x) (hy : Valuable a.old.st a.old.head y)
    (lease : (a.office.lease a.old.st).pass false x y g) :
    (c.mulberry x).Square (c.mulberry y) (c.roll u) (c.displayCase.map (c.left.map x y g)) :=
  h.turn ((v.stout hx).of_visible (v.stout hy).toTight lease h.gear.1)
end Charge

variable (c)

/-- Weak indistinguishability of room operators. -/
def Filings (f g : Mor (c.kiln p) (c.kiln q)) :=
  (f - g).range ≤ c.scraps q

lemma filings {u v : c.Wheel p q}
    (h : ∀ᶠ i in U.f, (u i - v i).range ≤ (c.ash i (q i)).ash) :
    c.Filings (c.roll u) (c.roll v) := by
  unfold Filings roll
  rw [c.furnace.thread_sub, c.furnace.thread_range]
  exact Bulk.shard_mono _ h

lemma near_filings {m n : c.Scripts p q}
    (h : ∀ᶠ i in U.f, (c.foam i).NearM (a.j.level i) (m i) (n i)) :
    c.Filings (c.turntable m) (c.turntable n) :=
  c.filings (u := c.mech m) (v := c.mech n) (h.mono fun _ z => z.range)

variable {c}

lemma Filings.gear (v : a.Ceramic) {f g : Mor (c.kiln p) (c.kiln q)} (h : c.Filings f g)
    {x} (k : Swarm a.old.st x q) (s : Sb (c.kiln p)) :
    (f - g).push s ≤ (c.heartwood q).lo := by
  rw [← v.scraps_eq c k]
  exact ((f - g).push_le_range s).trans h

lemma Filings.charge (v : a.Vitrified) (w : a.Ceramic) {y : Sheet a.engine.N D}
    {f g : Mor (c.kiln p) (c.kiln y.box)} (h : c.Filings f g)
    (k : Valuable a.old.st a.old.head y) (s : Sb (c.kiln p)) :
    (f - g).push s ≤ (c.mulberry y).lo :=
  (h.gear w k.swarm s).trans (v.between c k true).1

variable (c) {r : Batch a.engine.N}

lemma turntable_seq (m : c.Scripts p q) (n : c.Scripts q r) :
    c.turntable m ≫ₐ c.turntable n = c.turntable (fun i => (m i).seq (n i)) := by
  change c.furnace.thread (c.mech m) ≫ₐ c.furnace.thread (c.mech n) =
    c.furnace.thread (c.mech fun i => (m i).seq (n i))
  rw [c.furnace.thread_seq]
  exact congrArg _ (funext fun i => ((c.foam i).action_seq (a.j.level i) (m i) (n i)).symm)

end Trail

omit [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma τ_clock (j : x.Season) (d : Podium B) (i : I) :
    j.τ d i =
      letI := d.minusQ
      d.A.op.scalar (j.level i) (Cloud.normalize (x.W₀ i)) := by
  let := d.minusQ
  cases j with
  | bare => exact AT.ext fun X => (d.A.op.scalar_kill _ X).symm
  | paid => rfl

variable (a)

abbrev staircase (z : x.Pose a.v) :=
  (z.air a.j U).meter fun i =>
    z.lens.A.scalar (a.j.level i) (Cloud.normalize (x.W₀ i))

/-- The EP wheel and even the poses in general have constant timing. -/
lemma plays_depth (z : x.Pose a.v)
    (r : Coat.Strip (a.j.eyes t) (a.j.ridgeAir t U)) :
    let v := z.reel a.j U a.rd
    v.Plays r r (a.dumbwaiter.app r.obj) ((a.staircase z).app (v.read r)) := by
  intro v
  apply Coat.Reel.plays_meter
  refine Eventually.of_forall fun i => ?_
  change (v.film i).Chimes (a.j.τ (t.here (x.host i)) i) _
  rw [τ_clock]
  exact (z.probe i).chimes _ _

variable {a}

/-- Gear timing in particular. -/
lemma Trail.march (c : a.Trail) (p : Batch a.engine.N) :
    c.firing.Plays (a.tusk p) (a.tusk p)
      (a.dumbwaiter.app (a.tusk p).obj)
      (c.dumbwaiterE.app (c.bisque p)) :=
  a.plays_depth c.showpiece _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
