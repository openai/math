module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
public import OAI.NumberTheory.Transcendence.Torsion.ZHat

/-!
# Relative detector systems

Vocabulary in **dual** conventions (give the dual systems, the probe is
a vector). Matrices act on columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Curves Filter KaehlerDifferential
open scoped Topology Polynomial LaurentSeries

variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

abbrev Pt (A : Type) [CommRing A] := (Sp A).pt ℂ
abbrev Wire (x y : Pt A) := EtPath (Arch.toGeomPt x) (Arch.toGeomPt y)
abbrev walkWire [EtaleAnFacts] {x y : Pt A} : πpath x y → Wire x y :=
  Arch.path (ContinuousMap.id _)

/-- Pair a form with the velocity of a complex curve. -/
structure Velocity (c : ℂ → Pt A) (t : ℂ) (v : Ω[A⁄ℤ] →+ ℂ) : Prop where
  cont : ContinuousAt c t
  smul (a w) : v (a • w) = (c t).toRingHom a * v w
  deriv (a) : HasDerivAt (fun z => (c z).toRingHom a) (v (D ℤ A a)) t

abbrev inc (R : Type) [CommRing R] : GL n ℤ →* GL n R :=
  GeneralLinearGroup.map (algebraMap ℤ R)

variable (A n) in
structure Core where
  /-- Rows in de Rham coordinates; columns a pointwise Betti lattice basis.
  Not assumed continuous. -/
  frame : Pt A → GL n ℂ
  /-- Connection written as dY = W Y. -/
  W : Matrix n n Ω[A⁄ℤ]
  tr {x y : Pt A} : πpath x y → GL n ℤ
  tr_refl (x) : tr (.refl x) = 1
  tr_trans {x y z} (p : πpath x y) (q : πpath y z) :
    tr (p.trans q) = tr q * tr p

def Core.lift (X : Core A n) (g : Pt A → GL n ℤ) (x : Pt A) : GL n ℂ :=
  X.frame x * inc ℂ (g x)

structure Chart (X : Core A n) (U : Set (Pt A)) (g : Pt A → GL n ℤ) : Prop where
  opens : IsOpen U
  flat {x y} (p : Path x y) : (∀ t, p t ∈ U) → X.tr (.mk p) * g x = g y
  cont {x} : x ∈ U → ContinuousAt (X.lift g) x
  deriv {c t v} : Velocity c t v → c t ∈ U → ∀ i j,
    HasDerivAt (fun z => (X.lift g (c z)).val i j)
      ((X.W.map v * (X.lift g (c t)).val) i j) t

variable (A n) in
structure Deck extends Core A n where
  chart (x : Pt A) : ∃ U g, x ∈ U ∧ Chart toCore U g

variable (A n) in
/-- A system on Spec A, with chosen frames. -/
structure System extends Deck A n where
  sweep {x y : Pt A} : Wire x y → GL n ZHat
  sweep_refl (x) : sweep (x := x) (y := x) (.refl _) = 1
  sweep_trans {x y z} (p : Wire x y) (q : Wire y z) :
    sweep (p.trans q) = sweep q * sweep p
  cont {x y} : Continuous (sweep (x := x) (y := y))
  walk [EtaleAnFacts] {x y : Pt A} (p : πpath x y) :
    sweep (walkWire p) = inc ZHat (tr p)

structure Tags (X : System A n) (l : ℕ) [NeZero l]
    (D : Type) [CommRing D] [Algebra A D] [Algebra.Etale A D] [Module.Finite A D] where
  tag (x : Pt A) : (n → ZMod l) ≃ Sol x.toRingHom D
  sweep [ConnectedSpace (PrimeSpectrum A)] {x y} (p : Wire x y) (v) :
    p.trSol (tag x v) = tag y ((X.sweep p).val.map (ZHat.mod l) *ᵥ v)

/-- The second line and its punctures. -/
structure Screen (B : Type) [CommRing B] where
  Δ : Polynomial B
  monic : Δ.Monic
  sep : Δ.Separable
  zero : Δ.coeff 0 = 0

def pi (f : A →+* B) : C(Pt B, Pt A) :=
  ⟨(Sp.map f).pt, (Sp.map f).continuous_pt⟩

abbrev Screen.R (L : Screen B) := Localization.Away L.Δ

abbrev Screen.loc (L : Screen B) : B →+* L.R := algebraMap B L.R
def Screen.base (L : Screen B) : C(Pt L.R, Pt B) := pi L.loc

def Screen.z (L : Screen B) : L.R :=
  algebraMap (Polynomial B) L.R Polynomial.X

def Screen.coord (L : Screen B) (x : Pt L.R) : ℂ := x.toRingHom L.z

variable {L : Screen B}

/-- A family of cusp disks (take punctured disks). -/
structure Belt (L : Screen B) where
  radius : C(Pt B, ℝ)
  pos (x) : 0 < radius x
  clear (x : Pt B) (z : ℂ) : z ≠ 0 → ‖z‖ < radius x → L.Δ.eval₂ x.toRingHom z ≠ 0

def Belt.zone (b : Belt L) : Set (Pt L.R) :=
  {x | ‖L.coord x‖ < b.radius (L.base x)}

/-- The probe has a holomorphic germ written as a power series;
the integral vectors represent it in cusp disks only. -/
structure Probe (X : Core L.R n) where
  belt : Belt L
  wave : n → PowerSeries B
  vec : Pt L.R → (n → ℤ)
  flat {x y} (p : Path x y) :
    (∀ t, p t ∈ belt.zone) → (X.tr (.mk p)).val *ᵥ vec x = vec y
  reads {x} : x ∈ belt.zone → ∀ i,
    HasSum (fun j : ℕ => (L.base x).toRingHom (PowerSeries.coeff j (wave i)) * L.coord x ^ j)
      (((X.frame x).val *ᵥ fun a => (vec x a : ℂ)) i)

def Screen.Vert (L : Screen B) {x y : Pt L.R} (p : Path x y) : Prop :=
  ∀ t, L.base (p t) = L.base x

def Quiet (X : Core L.R n) : Prop :=
  ∀ b : Pt B, ∃ C : ℝ, ∀ (x : Pt L.R), L.base x = b →
    ∀ (p : Path x x), L.Vert p → (∀ t, C < ‖L.coord (p t)‖) → X.tr (.mk p) = 1

/-- Vertical continuations span. -/
def Echo {X : Core L.R n} {ι : Type} (P : ι → Probe X) : Prop :=
  ∀ y, Submodule.span ℚ {v : n → ℚ | ∃ (i : ι) (x : Pt L.R) (p : Path x y),
    x ∈ (P i).belt.zone ∧ L.Vert p ∧
    v = fun a => (((X.tr (.mk p)).val *ᵥ (P i).vec x) a : ℚ)} = ⊤

open scoped Pointwise

/-- A common arithmetic slope (through additive offsets). -/
def Slow (S : Submodule ℤ B) (f : LaurentSeries B) : Prop :=
  ∃ T : Submodule ℤ B, T.FG ∧ ∀ i, f.coeff i ∈ T * S ^ i.toNat

def Audible {X : System L.R n} (P : Probe X.toCore) (S : Submodule ℤ B)
    {D : Type} [CommRing D] [Algebra L.R D] [Algebra.Etale L.R D] [Module.Finite L.R D]
    {l : ℕ} [NeZero l] (T : Tags X l D) : Prop :=
  ∀ f : D, ∃ g : LaurentSeries B, Slow S g ∧
    ∀ x ∈ P.belt.zone, HasSum
      (fun i : ℤ => (L.base x).toRingHom (g.coeff i) * L.coord x ^ i)
      (T.tag x (fun a => (P.vec x a : ZMod l)) f)

/-- Indicator for estimates. -/
structure Quality (X : System L.R n) {ι : Type} (P : ι → Probe X.toCore) : Prop where
  quiet : Quiet X.toCore
  echo : Echo P
  gas : ∃ S : Submodule ℤ B, S.FG ∧ 1 ≤ S ∧
    (∀ i a, Slow S ((P i).wave a)) ∧
    ∀ (l : ℕ) [NeZero l] (D : Type) [CommRing D] [Algebra L.R D] [Algebra.Etale L.R D]
      [Module.Finite L.R D] (T : Tags X l D), ∀ i, Audible (P i) S T

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
