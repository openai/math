module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.RegisterControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ProductDilution
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuadraticTails

/-!
# Uniform disk clipping

*Arithmetic estimates* K3.4 assertions, in conjunction with the season of casts.
Underlying target space at the chosen replica exponent is the
amplified small space; the previous casts landed in its centered
part. Use `uMac` for macroscopic lengths and `signal` on the order
bound (so L·signal = LR in raw units).

Also supplements on polygonal approximation at a mesh chosen
before realizations, and on the T tail calculus.

Related Schanuel.Growth; also PeriodBounds.ThetaGates.CircleInterpolation for interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Visor

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit ShiftedLattice Filter
open scoped unitInterval

universe u v w

/-! ## Tail calculus -/

section

variable (X : Type u) [Lattice X] [Book X]

/-- ShiftedLattice from x into y (notation F_{y x}), rescaled by the unit U. -/
def strike {X : Type u} [Lattice X] [Book X] (U : ℝ) (x y : X) (s : ℝ) : ℝ :=
  call x y (U * s) / U

def T {X : Type u} [Lattice X] [Book X] (U b : ℝ) (x y : X) : ℝ :=
  ∫ s in Set.Ioi b, strike U x y s + strike U y x s

structure Calculus [MetricSpace X] [Space X] (U : ℝ) : Prop where
  finite (x y : X) (b : ℝ) : MeasureTheory.IntegrableOn (strike U x y) (Set.Ioi b)
  zero (x y : X) : 2 * T U 0 x y = (dist x y / U) ^ 2
  chain (p : ℕ) (v : ℕ → X) {b : ℝ} (h : 0 ≤ b) :
    T U b (v 0) (v p) ≤ p * ∑ i ∈ Finset.range p, T U (b/p) (v i) (v (i+1))
  geodesic (x y z w : X) {b : ℝ} (h : 0 ≤ b) (t : I) :
    T U b (chord x y t) (chord z w t) ≤
      (1 - (t:ℝ)) * T U b x z + t * T U b y w
  clipping (x y : X) {b : ℝ} (h : 0 ≤ b) :
    clip y x (b * U) = (y ⊔ shift x (-(b*U))) ⊓ shift x (b*U) ∧
    Strip (clip y x (b * U)) x (b * U) ∧
    (dist y (clip y x (b * U)) / U) ^ 2 = 2 * T U b x y
  continuous (x : X) (b : ℝ) : Continuous (fun y => clip y x (b * U))

end

/-- Shift example; replica number n can be arbitrary positive. -/
def ShiftExample : Prop :=
  ∀ {R : Type u} [GateSystem R] {P : R → Type v} [Wires P]
    [∀ A, Lattice (P A)] [∀ A, Book (P A)] [∀ A, MetricSpace (P A)]
    [∀ A, Priced (P A)] [LatticeAction P]
    {n : ℝ}, 0 < n → ∀ {A : R} (o : P A) (a : ℝ),
      let x := shift o (a * √n)
      dist x o / √n = |a| ∧ dist (x ⊠ x) (o ⊠ o) / √(2*n) = √2 * |a|

/-! ## Boundary mesh -/

def turn (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

section

variable {X : Type u} [MetricSpace X] [Space X]

def Mesh (n : ℕ) (v w : C(Circle, X)) : Prop :=
  ∀ i : ℤ, ∀ t : I,
    w (turn ((i+t)/n)) = chord (v (turn (i/n))) (v (turn ((i+1)/n))) t

/-- Filling of w, compared to f∘(filling of v). -/
def Close {Y : Type v} [MetricSpace Y] [WSpace X] [WSpace Y]
    (f : X → Y) (v : C(Circle, X)) (w : C(Circle, Y)) (b : ℝ) : Prop :=
  ∀ z ∈ Metric.closedBall (0 : ℂ) 1, dist (CAT.fill w z) (f (CAT.fill v z)) ≤ b

end

structure DiskApproximation : Prop where
  exists_unique {X : Type u} [MetricSpace X] [Space X]
    {n : ℕ} (hn : 0 < n) (v : C(Circle, X)) : ∃! w, Mesh n v w
  approx {X : Type u} [MetricSpace X] [Space X] [WSpace X]
    (v : C(Circle, X)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w, Mesh n v w → Close id v w ε
  transfer
    {X : Type u} [MetricSpace X] [Space X] [WSpace X]
    {J : Type v} {Y : J → Type u}
    [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)] [∀ j, WSpace (Y j)]
    {l : Filter J} {s : J → ℝ} {act : ∀ j, C(X, Y j)}
    (pic : Picture l s act) (v : C(Circle, X)) {ε : ℝ} (hε : 0 < ε) :
    -- can fix positive mesh arbitrarily before casting
    (∀ n : ℕ, 0 < n → ∀ w, Mesh n v w →
      ∀ᶠ j in l, ∀ y, Mesh n ((act j).comp v) y → Close (act j) w y (ε * s j)) ∧
    -- and for sufficiently fine mesh, comparisons directly with original
    ∀ᶠ n : ℕ in atTop, ∀ᶠ j in l, ∀ y, Mesh n ((act j).comp v) y →
      Close (act j) v y (ε * s j)

/-! ## Uniform clipping -/

section

open scoped Alphabet

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {A : Arena} [A.Fold] (p : F.SynchronizedShift A) {X : Type} [Alphabet X]

abbrev Air (F : ThermalInput) [F.Policy] (n : ℕ) (X : Type) [Alphabet X] :=
  AuxiliaryCompletion F.C F.Bin (F.page n X)

abbrev Window (p : F.SynchronizedShift A) := p.G.Cast F (Dome F.C F.Bin)

def view (c : Window p) (x : p.G X) : Air F c.n X := (c.act x).val

abbrev floorState (n : ℕ) : Air F n X := (F.sheet n X 0).val

def Protected {n : ℕ} (w : C(Circle, Air F n X)) (L : ℝ) :=
  ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    Strip (CAT.fill w z) (floorState n) (L * signal F.k n)

/-- Uniform tail control for the boundary. `Near` includes the exact
cast, but also polygonal and perturbed alternatives. -/
def Near (c : Window p) (v : C(Circle, p.G X)) (w : C(Circle, Air F c.n X)) (e : ℝ) :=
  ∀ z, dist (w z) (view p c (v z)) ≤ e * uMac F.k c.n

structure Guarantee (v : C(Circle, p.G X)) (ε L : ℝ) (c : Window p) : Prop where
  tail (w) (h : Near p c v w (ε/4)) (z : Circle) :
    2 * T (uMac F.k c.n) (√2 * L) (floorState c.n) (w z) ≤ (ε/2)^2
  clipper (w) (h : Near p c v w (ε/4)) :
    ∃ y : C(Circle, Air F c.n X),
      (∀ z, y z = clip (w z) (floorState c.n) (L * signal F.k c.n)) ∧
      Protected y L ∧
      Close id w y (ε/2 * uMac F.k c.n) ∧
      Close (view p c) v y (ε * uMac F.k c.n)
  any : ∃ y : C(Circle, Air F c.n X), Protected y L ∧
    Close (view p c) v y (ε * uMac F.k c.n)

structure Limit (H ε L : ℝ) (X : Type) [Alphabet X] [AddCommGroup X] : Prop where
  receipt (v : C(Circle, p.G X)) (hv : ∀ z, p.G.ShearControl (v z) 0 H) :
    ∀ᶠ c in p.season.L, Guarantee p v ε L c
  record (f : C(Circle, A X)) (hf : ∀ z, Arena.Caps 0 H (f z)) :
    (∃ v : C(Circle, p.G X),
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, CAT.fill v z = p.G.record (CAT.fill f z)) ∧
      ∀ z, p.G.ShearControl (v z) 0 H) ∧
    ∀ᶠ c in p.season.L, ∃ y : C(Circle, Air F c.n X), Protected y L ∧
      Close (view p c ∘ p.G.record) f y (ε * uMac F.k c.n)

end

def Uniform : Prop :=
  ∀ (D H ε : ℝ), 0 ≤ D → 0 ≤ H → 0 < ε → ∃ L : ℝ, 1 ≤ L ∧
    ∀ [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)], 1 < F.k →
    ∀ {A : Arena} [A.Fold] (p : F.SynchronizedShift A)
      (X : Type) [Alphabet X] [AddCommGroup X], width X ≤ D * Real.log F.k →
      Limit p H ε L X

/-- Also, the displayed geodesic-mean calculation (not needed
in our variant proof of uniform clipping). Here take the signed
swap in the direction that puts the sign on the anchor slot. -/
def Dilution : Prop :=
  ∀ [Digit] (A : Arena) {X : Type} [Alphabet X] [AddCommGroup X] (x : A X)
    {l u : ℝ}, Arena.Caps l u x →
    let c := A.anchor X l
    let d := dist c (A.anchor X u)
    let g : X × X ⇝ X × X := invG (shear id)
    let signed : X × X ⇝ X × X := swapG ⨟ Equiv.neg X ⨷ idG
    signed = g ⨟ swapG ⨟ shear id ⨟ swapG ⨟ g ∧
    run signed (x ⊠ c) = c ⊠ x ∧
    dist (c ⊠ x) (x ⊠ c) ≤ 2 * d ∧ dist x c ≤ d ∧
    d = (u-l) * √(width X) ∧
    Tray.InsertRule A ∧
    ∀ n, Tray.Dilutes c x c n

open scoped Alphabet

attribute [local instance] clipTail

/-- Also a quantitative interface on casts of any compact set subject
to the shear tests. -/
def CompactTail : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)], 1 < F.k →
    ∀ {A : Arena} [A.Fold] (p : F.SynchronizedShift A) {X : Type} [Alphabet X] [AddCommGroup X]
    {D H ε : ℝ}, 0 ≤ D → 0 ≤ H → width X ≤ D * Real.log F.k →
    ∀ {s : Set (p.G X)}, IsCompact s → (∀ x ∈ s, p.G.ShearControl x 0 H) → 0 < ε →
    ∀ᶠ c in p.season.L, ∀ x ∈ s, Rapid (c.act x).val (floorState _)
      (40 * H * √D * uMac F.k c.n) (ε * uMac F.k c.n)

structure Result : Prop where
  tail {X : Type u} [Lattice X] [Book X] [MetricSpace X] [Space X] [Priced X]
    {U : ℝ} (pos : 0 < U) : Calculus X U
  shift : ShiftExample.{v,u}
  mesh : DiskApproximation.{u,w}
  uniform : Uniform
  dilution : Dilution
  compact : CompactTail

end OAI.NumberTheory.Transcendence.PeriodBounds.Visor
