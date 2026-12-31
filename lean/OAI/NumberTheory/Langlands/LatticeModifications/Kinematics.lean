module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-!
# Geometric scan laws

Theorem API for calibrated motions at a donor. P4 `force:calibrate`,
`tag:reading`. Agreement laws handle moving tags as well. Rotations,
detection and quantitative denominator bills are separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit Matrix MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

/-- Strict chamber and period constraint, on folded colors. -/
def Ordered (p : Nat.Primes) (a : S.QuakeShape) (s : Bool) (t : S.clock.Color) : Prop :=
  S.clock.Strict (a.order s) t ∧ S.clock.Spread (logP p) t

/-- Weak dial conditions, including onset precedence for scalar expansions. -/
structure Dial.Sorted (d : S.Dial) (p : Nat.Primes) (a : S.QuakeShape) (s : Bool) :
    Prop extends Cursor.Ready (a.arr s) p d where
  mid (i) : d.t₁ i ≤ d.t₂ i
  late (i) : d.power i ≠ 0 → d.color (S.clock.onset i) ≤ d.extra i

namespace Scope

section

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

namespace Plate

def Realized (X : l.Plate a s) : Prop :=
  ∃ z : S.clock.Panel → StringTag p,
    let q : l.Quake := ⟨a,z⟩
    ∃ x, q.Presents X x

variable (X : l.Plate a s)

/-- Convenience for a recut path. -/
abbrev path (d : S.Dial) (b : Option S.clock.Aux) (j : ℝ) := (X.traj d b).shift j

abbrev lat (i) := Coset.mk (AinfC p) (X.vertex i)
abbrev ap (i) := Coset.mk (AinfC p) (fun _ : Unit => X.aux i)

abbrev post :
    (i : (a.profile s).Panel) →
      Coset ((a.profile s).size i) ((a.profile s).Factors i) (AinfC p) (FrameC p)
  | .inl i => X.lat i.succ
  | .inr i => X.ap i

/-- Tags agree to depth (association allowed), panels agree to
given post-vertex depths, and a residual agreement in the no-leg case.
Depths in natural log units. -/
structure Near (Y : l.Plate a s) (f : S.clock.Panel → ℝ) : Prop where
  tag (i) :
    ∃ c : (AinfC p)ˣ,
      (X.z i).val - (Y.z i).val * algebraMap (AinfC p) _ c ∈ Fr.ideal p (f i)
  close (i) : Coset.Close (Fr.ideal p (f ((a.arr s).panelEquiv i))) (X.post i) (Y.post i)
  empty : IsEmpty S.Leg → ∃ r > 0, Coset.Close (Fr.ideal p r) (X.lat 0) (Y.lat 0)

end Plate

lemma Quake.Presents.realized {q : l.Quake} {X : l.Plate q.shape s} {x}
    (h : q.Presents X x) : X.Realized := ⟨q.tag,x,h⟩

variable {q : l.Quake}

def Quake.Site.plate (x : q.Site s) := q.plate x.base x.string

lemma Quake.Site.realized (x : q.Site s) : x.plate.Realized :=
  (q.presents_plate ..).realized

abbrev Quake.Site.path (x : q.Site s) (d : S.Dial) (b : Option S.clock.Aux) (j : ℝ) :=
  (x.traj d b).shift j

end

/-- Scan laws (at one scope). -/
structure Kinematics (l : S.Scope p) : Prop where
  sorted {a s t} (ht : t ∈ closure {t | Ordered p a s t}) (v) :
    (S.dial t v).Sorted p a s
  step {a s} (X : l.Plate a s) (d b j) :
    StepOn (X.path d b j).M (slit p)
  sane {a s} {X : l.Plate a s} (hx : X.Realized)
      {d} (hd : Cursor.Ready (a.arr s) p d) (b j) :
    (X.path d b j).Sane
  repr {q : l.Quake} {s} {X : l.Plate q.shape s} {x : q.Site s}
      (hx : q.Presents X x.string) (hh : toAuto X.h = x.label)
      (d b j) : (X.path d b j).Fully (x.path d b j) 1
  offset {q : l.Quake} {s} (x : q.Site s) (g : Offset S.n F) (d b j) :
    (x.path d b j).Fully ((x.offset g).path d b j) (S.move b g)⁻¹
  wall {q : l.Quake} (x : q.Pair) {d}
      (hd : ∀ s, Cursor.Ready (q.arr s) p d) (s s' b j) :
    ((x.site s).path d b j).Fully ((x.site s').path d b j) 1
  clock (B : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ δ > 0,
    ∀ {a s} {X : l.Plate a s} (_ : X.Realized) (v) {t t' : S.clock.Color}
      (_ : Cursor.Ready (a.arr s) p (S.dial t v))
      (_ : Cursor.Ready (a.arr s) p (S.dial t' v))
      (_ : ‖t‖ ≤ B) (_ : dist t t' < δ) (b j),
        (X.path (S.dial t v) b j).Change (X.path (S.dial t' v) b j) ε
  near {a s} {X Y : l.Plate a s} (hx : X.Realized) (hy : Y.Realized)
      (hh : toAuto X.h = toAuto Y.h)
      {d : S.Dial} (hd : d.Sorted p a s) {t j : ℝ} (ht : 0 < t)
      {f} (hc : X.Near Y f)
      (hf : ∀ i, t * Real.exp j * S.clock.speed d.color i ≤ f i) (b) :
    (X.path d b j).See (Y.path d b j) 1 t

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.LatticeModifications

class HaveKinematics : Prop where
  laws {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : l.Kinematics

lemma FieldSetup.Scope.kinematics [HaveKinematics] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) :
    l.Kinematics := HaveKinematics.laws l

end OAI.NumberTheory.Langlands.LatticeModifications
