module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Plot
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-!
# Field for local hiring

P4, "The price of one coordinate". Internal geometry seam.
Native reading. Year-uniform geometry turning an exact price
request on a family of labels into a single plot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Pin Digit Real Fr Traj Rates Filter FieldSetup FieldSetup.Scope
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}

/-- Parameters of one hijack request (one detector, many customers).
Here `u` is the base duration unit; it can differ from a later gauge
of financial thresholds by a bounded positive factor. -/
structure FieldTrip (X : q.Loupe (fun _ => s)) (D g : ℝ) (m : Micro) (u : ℝ) where
  z : S.clock.Osc → ℝ
  color : S.clock.Color
  j : ℝ
  i : S.clock.Osc
  band : Pin
  pos : 0 < u
  cone : ∃ c, q.Toll c ∧ q.shape.Clear (fun _ => s) p ((p : ℝ)*c + u*g) z
  norm : ‖color‖ ≤ D
  ord : Ordered p q.shape s color
  recut : j ≤ 1
  op : band.Open
  short : band.hi ≤ band.lo * p
  slot : Slot S band color i.1 j
  depth : band.depth = z i + u*g
  shelf : (play X.center s color i.1 j).Bounded (exp (m.lg ^ 2))

variable {D g : ℝ} {m : Micro} {u : ℝ}

abbrev FieldTrip.signal (f : FieldTrip X D g m u) (x : q.Pair) :=
  play x s f.color f.i.1 f.j

/-- Test prices indexed by duration, cooled duration, sample depth. -/
structure Case (f : FieldTrip X D g m u) (t c : ℝ)
    (d : S.clock.Osc → ℝ) (x : q.Pair) : Prop where
  label : x.label = X.center.label
  depth : x ∈ X.shell d
  exact : Pin.Target X x d
  pitch : Pitched p d
  zle : f.z ≤ d
  cpos : 0 < c
  chill : ∃ d₀ : S.clock.Panel → ℝ, (∀ i, 0 < d₀ i) ∧
    (∀ i : S.clock.Osc, d₀ i.1 ≤ d i) ∧
    ∀ i, S.clock.reads i = S.clock.reads f.i.1 →
      c * exp f.j * S.clock.speed f.color i ≤ d₀ i
  range : t ≤ u*4
  reach : t ≤ f.band.cap
  fit : f.band.hi * d f.i ≤ t

def FieldGood (l : S.Scope p) (D g B : ℝ) (m : Micro) : Prop :=
  ∀ {q : l.Quake} {s} {X : q.Loupe (fun _ => s)} {u} (f : FieldTrip X D g m u),
    ∃ P : Plot (f.signal X.center) f.band B m u, ∀ {t c d x},
      Case f t c d x → P.Hit t c (d f.i) (f.signal x)

/-- Uniform plot supply. -/
class FieldAPI (l : S.Scope p) : Prop where
  good (D : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ B > (0 : ℝ), ∀ᶠ m in comap Micro.M atTop, FieldGood l D g B m


/-- Kinematics through selected panels only. -/
def Solo (l : S.Scope p) : Prop :=
  ∀ {q : l.Quake} {s} (x y : q.Site s), x.label = y.label →
    ∀ {d : S.Dial}, d.Sorted p q.shape s →
    ∀ {t j : ℝ}, 0 < t →
    ∀ {f}, x.plate.Near y.plate f → (∀ i, 0 < f i) →
    ∀ {b}, (∀ i, S.clock.reads i = b → t*exp j*S.clock.speed d.color i ≤ f i) →
      (x.path d b j).See (y.path d b j) 1 t

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
