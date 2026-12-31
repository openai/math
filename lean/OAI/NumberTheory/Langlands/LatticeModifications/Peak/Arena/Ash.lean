module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.SmokeBox

/-!
# Year-local assay of a Flame

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology
open PIT.Forge Cube

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

/-- The Runs-local predicate. -/
def FlameMotor (p : PIT.Forge v.machine) (W : v.Years → Tokens) (q : ℚ)
    {Y : Fin (n+1) → v.Years → Tokens} {E : Battery v.machine}
    (f : ∀ j, StepOp (Y j) E)
    (y : v.Years) (u : p.net.mode y) (k : ℕ) :=
  ∃ w, (mixer f y).Runs (v.machine.bench y).rank w ∧
    ∀ j, (p.Atom v.st W (fun _ => k) y u).Wreath (count k q) _ (w j)

/-- All unbounded assay parameters that we can keep in a common space of tests: picker,
axes data, test input. See `test` for layer conditions. -/
structure Ash (v : Arena S B) (n : ℕ) where
  u : v.Pick
  Y : Fin (n+1) → v.Years → Tokens
  E : Battery v.machine
  f : ∀ j, StepOp (Y j) E
  A : v.Years → Tokens
  m : v.Years → Marker

namespace Ash

def paste (z : v.turret.T → v.Ash n) : v.Ash n where
  u t := (z t).u t
  Y j y := (z y.1).Y j y
  E y := (z y.1).E y
  f j := fun y => ((z y.1).f j).val y
  A y := (z y.1).A y
  m y := (z y.1).m y

variable (z : v.Ash n)

def inc : Option (Fin (n+1)) → v.Years → Tokens
  | none => full z.Y
  | some j => z.Y j

def apart (y : v.Years) := Pairwise fun j l => Disjoint (z.Y j y) (z.Y l y)

variable (d : Dawn v) (s : Stock v) (W : v.Years → Tokens) (q : ℚ) (x : Qty)
  (c : Option (Fin (n+1)))

/-- Layer-local conditions. These stitch without any control on paid cost (`mix`).
Crucially `FlameMotor` takes the *actual* selected mask, and stitching selects a legitimate
picker as this is a layer variable. -/
def test (t : v.turret.T) (k : ℕ) :=
  v.Syllable x t z.A z.m ∧ ∀ᶠ i in v.wheel.U.f,
    let y := (t,i)
    (z.A y).Plain ∧ Disjoint (z.A y) (z.inc c y) ∧
    (v.st.K y).Before (z.inc c y) (z.m y).word ∧
    z.apart y ∧ FlameMotor (d.forge s n) W q z.f y (z.u t) k

variable {d s W q x c}

lemma mix {r : v.turret.T → v.Ash n} {t k} (h : (r t).test d s W q x c t k) :
    (paste r).test d s W q x c t k :=
  ⟨⟨h.1.role,h.1.age⟩, by cases c <;> exact h.2⟩

lemma read {k : v.turret.T → ℕ} (w : v.F.White x)
    (h : ∀ᶠ t in v.U.f, z.test d s W q x c t (k t)) :
    OrdMark v.wide x z.A z.m ∧ Fits v.wide z.A z.m (z.inc c) ∧
    (∀ᶠ y in v.st.U.f, z.apart y) ∧
    (d.forge s n).Runs v.st W (k ∘ Prod.fst) (Envelope.selection z.u) q z.f :=
  ⟨⟨mark_syllables w (h.mono fun _ e => e.1),
      year h fun _ e => e.2.mono fun _ g => g.1⟩,
    ⟨year h fun _ e => e.2.mono fun _ g => g.2.1,
      year h fun _ e => e.2.mono fun _ g => g.2.2.1⟩,
    year h fun _ e => e.2.mono fun _ g => g.2.2.2.1,
    year h fun _ e => e.2.mono fun _ g => g.2.2.2.2⟩

lemma write {k : v.turret.T → ℕ} (h : OrdMark v.st x z.A z.m)
    (f : Fits v.st z.A z.m (z.inc c)) (a : ∀ᶠ y in v.st.U.f, z.apart y)
    (r : (d.forge s n).Runs v.st W (k ∘ Prod.fst) (Envelope.selection z.u) q z.f) :
    ∀ᶠ t in v.U.f, z.test d s W q x c t (k t) :=
  (syllables h.toMark).and ((UFrame.eventually_prod _).mp
    (h.plain.and (f.disj.and (f.before.and (a.and r)))))

variable (P)

/-- Definitional: costs local at y (through z) and the aperture at y. -/
def pay (l : Fin (n+1)) (c : Bool) (a b : v.Sky) (y : v.Years) : ℝ :=
  let D := P.cloud z.u
  let A := z.A y
  let B := A ∪ z.Y l y
  (P.lamp z.u y).ν
    (((z.f l).push (D.cut a c) y A B).defect ((D.cut (a+b) c).wr y B (z.E y))) /
    v.st.unit z.m y

def cube (d : ℕ) (a b : v.Sky) (y : v.Years) : ℝ :=
  let D := P.cloud z.u
  (P.lamp z.u y).ν
    (tooth z.f (fun i => D.hi (a + level i • b)) (fun i => D.lo (a + level i • b))
      y (fun i => z.A y ∪ fill z.Y i y) d) / v.st.unit z.m y

end Ash

namespace Envelope
variable (P) (d : Dawn v) (s : Stock v) (n : ℕ) (W : v.Years → Tokens) (q : ℚ)

/-- Annual fee payment as an assay. Cost is evaluated locally by making up the missing
aperture data (only actual aperture in the layer is consulted by each charge). Similarly
for KS. The `mix` definitionally costs the same. -/
def pay (l : Fin (n+1)) (c : Bool) (x : Qty) (f : v.m.Q.Yaw) :
    Turret.Assay v.turret I (v.Ash n) where
  test t k _ z := z.test d s W q x (some l) t k
  cost t _ j z i := z.pay P l c ((Sway.const _ j).drift,f) (v.horizon (d.rate q).yaw) (t,i)
  mix z := ⟨Ash.paste z, fun _ _ _ h => ⟨Ash.mix h,rfl⟩⟩

def cube (l : ℕ) (x : Qty) (f : v.m.Q.Yaw) :
    Turret.Assay v.turret I (v.Ash n) where
  test t k _ z := z.test d s W q x none t k
  cost t _ j z i := z.cube P l ((Sway.const _ j).drift,f) (v.horizon (d.rate q).yaw) (t,i)
  mix z := ⟨Ash.paste z, fun _ _ _ h => ⟨Ash.mix h,rfl⟩⟩

variable {P d s n W q}

/-- Fixing an aperture recovers a global estimate from wide-station payment. -/
lemma Simmer.pay {k} (h : P.Simmer d s n W k q)
    (l c x a) (w : v.F.White x) (g : v.clear x a) :
    (P.pay d s n W q l c x a.2).Cheap v.wheel.U (fun _ => k) a.1 := by
  intro z hz
  obtain ⟨m,f,e,r⟩ := z.read (d:=d) (s:=s) (W:=W) (q:=q) (c:=some l) (k:=fun _ => k) w hz
  exact (h z.u z.f e r).pay g l c z.A z.m m f

lemma Simmer.cube {k} (h : P.Simmer d s n W k q) (p : v.m.Good)
    (b : v.bright (d.rate q).width (v.horizon (d.rate q).yaw))
    (l x a) (w : v.F.White x) (g : v.bright x a) :
    (P.cube d s n W q l x a.2).Cheap v.wheel.U (fun _ => k) a.1 := by
  intro z hz
  obtain ⟨m,f,e,r⟩ := z.read (d:=d) (s:=s) (W:=W) (q:=q) (c:=none) (k:=fun _ => k) w hz
  exact (h z.u z.f e r).cube x a (fun _ => g.steps p b _) z.A z.m m f l

end Envelope
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
