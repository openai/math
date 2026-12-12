module

public import OAI.NumberTheory.Transcendence.Exponential.RR.Output
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathDeriv
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Disk
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith KaehlerDifferential Matrix
open Real (exp log)
open scoped Kronecker

section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {D I α Ω : Type}

/-- Rational point. -/
abbrev Point (k A : Type) [Field k] [CommRing A] [Algebra k A] :=
  Sol (RingHom.id k) A

/-! ## The connection -/

section

variable [Fintype I] [DecidableEq I] [Fintype α]
  (ω : α → Ω[A⁄k]) (M : α → Matrix I I k)

def Stops (r : ℕ) : Prop :=
  ∀ l : List α, r < l.length → (l.map M).prod = 0

variable {σ : k →+* ℂ}

/-- Horizontal solution on path classes with source x. `HasPathDerivAt`
tests the derivative on holomorphic disks through the endpoint,
after any given continuation. -/
structure Fundamental (x : Sol σ A) (T : PathFn x (Matrix I I ℂ)) : Prop where
  initial : T (.refl x) = 1
  deriv {y} (γ : πpath x y) (i j) :
    HasPathDerivAt (fun _ p => T p i j) γ
      (fun u z => ((∑ a, (oneForm σ (ω a)).eval u z • (M a).map σ) * T γ) i j)

/-- Complex parallel transport. Defined by prescription;
see `Certificate` for existence & uniqueness. -/
def parallel {x y : Sol σ A} (γ : πpath x y) : Matrix I I ℂ :=
  (Classical.epsilon (Fundamental ω M x)) γ

end

/-! ## Covers and sheets -/

/-- Points over given point. -/
abbrev Over (Y : FinEt k A) [Field Ω] {σ : k →+* Ω} (x : Sol σ A) :=
  {p : Sol σ Y // p.restrict A = x}

variable [Algebra k qbar]

/-- Sheets over a rational point. -/
abbrev Sheet (Y : FinEt k A) (a : Point k A) :=
  Over Y (a.extend (algebraMap k qbar))

open scoped TensorProduct in
/-- Geometrically connected, Galois (deck transitive on the geometric
fiber), rational point above a. -/
structure GaloisCover (Y : FinEt k A) (a : Point k A) : Prop where
  geo : GeoConn k Y
  deck (p q : Sheet Y a) :
    ∃ g : (qbar ⊗[k] Y) ≃ₐ[qbar] (qbar ⊗[k] Y),
      (∀ x : A, g (1 ⊗ₜ[k] algebraMap A Y x) = 1 ⊗ₜ[k] algebraMap A Y x) ∧
      ∀ y, (Sol.extendTensor (σ := RingHom.id qbar) p.val) (g (1 ⊗ₜ[k] y)) = q.val y
  point : Nonempty (Over Y a)

/-- Splitting field of the given fibers, with i. -/
def split (Y : FinEt k A) (s : Set (Point k A)) : Subfield qbar :=
  Subfield.closure <|
    Set.range (algebraMap k qbar) ∪ {z | z^2 = -1} ∪
      ⋃ a ∈ s, ⋃ p : Sheet Y a, Set.range p.val

def FieldBounds (K : Subfield qbar) (b : ℝ) : Prop :=
  ∃ _ : NumberField K, log (Module.finrank ℚ K) ≤ b ∧
    log (NumberField.rootDiscr K) ≤ b

variable {Y : FinEt k A} {a : Point k A}

/-- Embed the sheets using any `v` lifting `σ`. -/
def conjugate [Field Ω] {σ : k →+* Ω} (v : Sol σ qbar)
    (p : Sheet Y a) : Over Y (a.extend σ) :=
  ⟨(p.val.map v.toRingHom).ofEq (RingHom.ext v.commutes), by
    ext x
    change v ((p.val.restrict A) x) = σ (a x)
    rw [p.property]; exact v.commutes _⟩

/-! ## Archimedean claims -/

abbrev Loops (a : Point k A) (σ : k →+* ℂ) :=
  FundamentalGroup _ (a.extend σ)

/-- Generators for rank tests (e.g. finite). -/
structure Tests (a : Point k A) where
  loops (σ : k →+* ℂ) : Set (Loops a σ)
  generates σ : Subgroup.closure (loops σ) = ⊤

variable {σ : k →+* ℂ}

open scoped Classical in
/-- Sheet monodromy in a given basis at a conjugate embedding. -/
def sheets (e : D ≃ Sheet Y a) (v : Sol σ qbar)
    (γ : Loops a σ) : Matrix D D ℂ :=
  of fun i j => if (Y.proj_finCovering σ).covering.monodromy γ (conjugate v (e j)) =
    conjugate v (e i) then 1 else 0

variable [Fintype α] [Fintype I] [DecidableEq I]

/-- Monodromy on sheets times the connection. -/
def monodromy (ω : α → Ω[A⁄k]) (M : α → Matrix I I k)
    (e : D ≃ Sheet Y a) (v : Sol σ qbar) (γ : Loops a σ) :=
  sheets e v γ ⊗ₖ parallel ω M γ

/-- Rank test in coordinates given by a matrix and its inverse. -/
def Passes [Fintype D] (ω : α → Ω[A⁄k]) (M : α → Matrix I I k)
    (e : D ≃ Sheet Y a) (g : Tests a) (v : Sol σ qbar)
    {W J : Type} [Fintype W] [Fintype J] [DecidableEq W] [DecidableEq J]
    (C : Matrix (W × D × J) (D × I) ℂ)
    (B : Matrix (D × I) (W × D × J) ℂ) (τ : ℝ) : Prop :=
  ∀ γ ∈ g.loops σ, (C * monodromy ω M e v γ * B - (1 ⊗ₖ (sheets e v γ ⊗ₖ 1))).rank ≤
    τ * Fintype.card (D × I)

def R (D : Type) (r : ℕ) : ℝ :=
  2 + log (1+r) + log (Nat.card D)

variable [NumberField k]

/-- The input box (`h` will be a fixed small power of P). -/
structure Allowed (D : Type) (M : α → Matrix I I k) (r : ℕ) (h : ℝ) : Prop where
  dim : log (Nat.card (D × I)) ≤ h
  depth : r ≤ h
  size : affineHeight (fun p : _ × _ × _ => M p.1 p.2.1 p.2.2) ≤ h
  stops : Stops M r

/-- Field, approximation, size and sensitivity assertions for the instruction.
In the rank test `W` is the inert index, `J` says how many copies of the sheet
system. Even allowed to test in coordinates `C` with log-positive entry size
≤ P (both ways). -/
structure Conclusion [Fintype D]
    (ω : α → Ω[A⁄k]) (g : Tests a)
    (γ₀ : Loops a σ) (v₀ : Sol σ qbar) (M : α → Matrix I I k)
    (e : D ≃ Sheet Y a)
    (P : ℝ) (r c : ℕ) {L : ℕ} (H : Gate (D × I) L qbar) : Prop where
  field : FieldBounds (split Y {a}) (R D r ^ c)
  instruction :
    Instruction (split Y {a}) v₀.toRingHom (monodromy ω M e v₀ γ₀) (R D r) c H
  sensitivity {σ' : k →+* ℂ} (v : Sol σ' qbar)
      (W J : Type) [Fintype W] [Fintype J] [DecidableEq W] [DecidableEq J]
      (C : Coord (W × D × J) (D × I) ℂ) (τ : ℝ) :
    C.Small P → 0 ≤ τ →
    Passes ω M e g v C.mat C.inv τ →
    Sensitive P (R D r) c L (H.map v) C τ

/-! ## Disk supplement -/

section
variable {l : Line k} {a b : Point k l.R} {Y : FinEt k l.R}
variable {p : ℕ} [Fact p.Prime] {v : k →+* ℂ_[p]}

open Polynomial in
/-- View a finite étale cover of an open line as a `Cover`. -/
def cover (Y : FinEt k l.R) : Cover l :=
  letI := ((algebraMap l.R Y).comp (algebraMap k[X] l.R)).toAlgebra
  { carrier := Y
    towerPoly := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }

/-- Embed sheet with coordinate recorded. -/
def atFiber (w : Sol v qbar) (x : Sheet Y a) :
    (cover Y).Fiber v (v (a l.t)) :=
  ⟨(conjugate w x).val, DFunLike.congr_fun (conjugate w x).property _⟩

def Matching (ea : D ≃ Sheet Y a) (eb : D ≃ Sheet Y b)
    (w : Sol v qbar) (m : Equiv.Perm D) : Prop :=
  ∀ i, (cover Y).DiskMatch (atFiber w (eb i)) (atFiber w (ea (m i)))

open PowerSeries

/-- Taylor expansion in `dz` coordinates. -/
def series (a : Point k l.R) (v : k →+* ℂ_[p]) (ω : Ω[l.R⁄k]) : PowerSeries ℂ_[p] :=
  (Cover.unit l).taylor (a.extend v) ((Cover.unit l).ω.symm ω)

/-- Hypotheses at a finite embedding. -/
structure Disk (ω : α → Ω[l.R⁄k]) (a b : Point k l.R)
    (v : k →+* ℂ_[p]) : Prop where
  integral : ‖v (a l.t)‖ ≤ 1
  close : ‖v (a l.t - b l.t)‖ < 1
  ordinary z : ‖z - v (a l.t)‖ < 1 → l.d.eval₂ v z ≠ 0
  forms i n : ‖coeff n (series a v (ω i))‖ ≤ 1

structure FundamentalDisk (ω : α → Ω[l.R⁄k]) (M : α → Matrix I I k)
    (b : Point k l.R) (v : k →+* ℂ_[p]) (G : Matrix I I (PowerSeries ℂ_[p])) : Prop where
  initial : G.map constantCoeff = 1
  deriv : G.map PowerSeries.derivative =
    (∑ i, series b v (ω i) • ((M i).map v).map PowerSeries.C) * G

/-- Transport matrix (connection part) from b to a. -/
def Carries (ω : α → Ω[l.R⁄k]) (M : α → Matrix I I k) (a b : Point k l.R)
    (v : k →+* ℂ_[p]) (T : Matrix I I ℂ_[p]) : Prop :=
  ∃ G, FundamentalDisk ω M b v G ∧
    ∀ i j, HasSum (fun n => coeff n (G i j) * v (a l.t - b l.t)^n) (T i j)

/-- Add sheet permutation to transport. Columns travel from `i` to `m i`. -/
def attach [DecidableEq D] [Field Ω] (m : Equiv.Perm D)
    (T : Matrix I I Ω) : Matrix (D × I) (D × I) Ω :=
  (of fun i j => if m j = i then 1 else 0) ⊗ₖ T

/-- Degree & height bound on transport representatives. -/
structure Representative {ι : Type} (f : Matrix I I (MvPolynomial ι k))
    (d : ℕ) (h : ℝ) : Prop where
  degree i j : (f i j).totalDegree ≤ d
  height : affineHeight (fun p : _ × _ × _ => (f p.1 p.2.1).coeff p.2.2) ≤ h

/-- Family supplement.

Take arbitrary polynomial representatives on the connection part, and an
arbitrary sheet identification. Get the assertions simultaneously:

* finite approximation at any appropriate realization of disk transport;
* sensitivity at any bounded complex parameter where representatives
  evaluate to mutual inverses.

Thus no mention of the parameter variety is necessary. -/
structure Supplement [Fintype D] [DecidableEq D]
    (ω : α → Ω[l.R⁄k]) (gb : Tests b)
    (M : α → Matrix I I k) (ea : D ≃ Sheet Y a) (eb : D ≃ Sheet Y b)
    (P h : ℝ) (r c : ℕ) {L : ℕ} (H : Gate (D × I) L qbar) : Prop where
  field : FieldBounds (split Y {a,b}) (R D r ^ c)
  family (Q : ℝ) (hQ : L ≤ Q) (ι : Type) [Fintype ι] (hι : Fintype.card ι ≤ h)
      (f g : Matrix I I (MvPolynomial ι k)) (d : ℕ) (hd : d ≤ h)
      (hf : Representative f d h) (hg : Representative g d h) (m : Equiv.Perm D) :
    ∃ H' : Gate (D × I) L (MvPolynomial ι qbar),
      PolySize (split Y {a,b}) (2*d) (Q * R D r ^ c) H' ∧
      (∀ (p : ℕ) [Fact p.Prime] (_ : ¬ p ∣ Fintype.card D)
        (v : k →+* ℂ_[p]) (_ : Disk ω a b v)
        (w : Sol v qbar) (_ : Matching ea eb w m)
        (x : ι → ℂ_[p]),
        let f₁ := f.map (MvPolynomial.eval₂Hom v x)
        let g₁ := g.map (MvPolynomial.eval₂Hom v x)
        f₁ * g₁ = 1 → Carries ω M a b v f₁ →
          MatSmall (-Q) (H'.map (MvPolynomial.eval₂Hom w.toRingHom x) - H.map w)) ∧
      (∀ (σ : k →+* ℂ) (w : Sol σ qbar) (x : ι → ℂ)
        (_ : ∀ i, ‖x i‖ ≤ exp (√P)),
        let f₁ := f.map (MvPolynomial.eval₂Hom σ x)
        let g₁ := g.map (MvPolynomial.eval₂Hom σ x)
        f₁ * g₁ = 1 →
          ∀ (W J : Type) [Fintype W] [Fintype J] [DecidableEq W] [DecidableEq J]
            (C : Coord (W × D × J) (D × I) ℂ) (τ : ℝ),
          C.Small P → 0 ≤ τ →
          Passes ω M eb gb w (C.mat * attach m f₁) (attach m.symm g₁ * C.inv) τ →
          Sensitive P (R D r) c Q (H'.map (MvPolynomial.eval₂Hom w.toRingHom x)) C τ)

end
end

open Filter

/-- General Riemann–Roch instruction theorem. -/
def General : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k qbar]
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A] (_ : GeoConn k A)
    (a : Point k A)
    (α : Type) [Fintype α] (ω : α → Ω[A⁄k])
    (σ : k →+* ℂ) (γ₀ : Loops a σ)
    (g : Tests a),
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ᶠ P : ℝ in atTop,
  ∀ (Y : FinEt k A) (_ : GaloisCover Y a)
    (D I : Type) [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    (M : α → Matrix I I k) (r : ℕ) (_ : Allowed D M r (P^δ))
    (e : D ≃ Sheet Y a)
    (v : Sol σ qbar)
    (L : ℕ) (_ : P ≤ L),
  ∃ H : Gate (D × I) L qbar, Conclusion ω g γ₀ v M e P r c H

/-- Riemann–Roch instruction theorem with finite-place supplement. -/
def Plus : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k qbar]
    (l : Line k) (a b : Point k l.R)
    (α : Type) [Fintype α] (ω : α → Ω[l.R⁄k])
    (σ : k →+* ℂ) (γ₀ : Loops a σ)
    (ga : Tests a) (gb : Tests b),
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ᶠ P : ℝ in atTop,
  ∀ (Y : FinEt k l.R) (_ : GaloisCover Y a)
    (D I : Type) [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] [Nonempty I]
    (M : α → Matrix I I k) (r : ℕ) (_ : Allowed D M r (P^δ))
    (ea : D ≃ Sheet Y a)
    (v : Sol σ qbar)
    (L : ℕ) (_ : P ≤ L),
  ∃ H : Gate (D × I) L qbar,
    Conclusion ω ga γ₀ v M ea P r c H ∧
    ∀ eb : D ≃ Sheet Y b, Supplement ω gb M ea eb P (P^δ) r c H

/-! ## Applicability certificates -/

structure ComplexCertificate (k A : Type) [Field k] [NumberField k] [Algebra k qbar]
    [CommRing A] [Algebra k A] (a : Point k A) : Prop where
  tests : ∃ g : Tests a, ∀ σ, (g.loops σ).Finite
  sheets (Y : FinEt k A) (b : Point k A) :
    Finite (Sheet Y a) ∧ Nonempty (Sheet Y a ≃ Sheet Y b)
  conjugates (Y : FinEt k A) {Ω : Type} [Field Ω] {σ : k →+* Ω} (v : Sol σ qbar) :
    Function.Bijective (conjugate (Y := Y) (a := a) v)
  horizontal (α : Type) [Fintype α] (ω : α → Ω[A⁄k])
      (I : Type) [Fintype I] [DecidableEq I]
      (M : α → Matrix I I k) (r : ℕ) (h : Stops M r)
      (σ : k →+* ℂ) (x : Sol σ A)
      (T : PathFn x (Matrix I I ℂ)) :
    Fundamental ω M x T ↔ ∀ y (γ : πpath x y), T γ = parallel ω M γ

open PowerSeries in
structure DiskCertificate (k : Type) [Field k] [NumberField k] [Algebra k qbar]
    (l : Line k) (a b : Point k l.R)
    (α : Type) [Fintype α] (ω : α → Ω[l.R⁄k])
    (p : ℕ) [Fact p.Prime] (v : k →+* ℂ_[p]) : Prop where
  analytic (Y : FinEt k l.R) (h : GaloisCover Y a)
      (hp : ¬ p ∣ Nat.card (Sheet Y a))
      (z : ℂ_[p]) (hz : ‖z - v (a l.t)‖ < 1) :
    (cover Y).DiskConnected v (.id _) (v (b l.t)) z
  matching (Y : FinEt k l.R) (h : GaloisCover Y a)
      (D : Type) (ea : D ≃ Sheet Y a) (eb : D ≃ Sheet Y b)
      (hp : ¬ p ∣ Nat.card D) (w : Sol v qbar) :
    ∃! m, Matching ea eb w m
  solution (I : Type) [Fintype I] [DecidableEq I]
      (M : α → Matrix I I k) (r : ℕ) (h : Stops M r) :
    (∃! G, FundamentalDisk ω M b v G) ∧
    (∀ G, FundamentalDisk ω M b v G →
      ∀ t : ℂ_[p], ‖t‖ < 1 → ∀ i j, Summable (fun n => coeff n (G i j) * t^n)) ∧
    ∃ T, Carries ω M a b v T ∧ IsUnit T

structure Certificate : Prop where
  complex (k A : Type) [Field k] [NumberField k] [Algebra k qbar]
      [CommRing A] [Algebra k A] [SmoothCurve k A] (h : GeoConn k A) (a : Point k A) :
    ComplexCertificate k A a
  line (k : Type) [Field k] [NumberField k] (l : Line k) :
    SmoothCurve k l.R ∧ GeoConn k l.R
  disk (k : Type) [Field k] [NumberField k] [Algebra k qbar]
      (l : Line k) (a b : Point k l.R)
      (α : Type) [Fintype α] (ω : α → Ω[l.R⁄k])
      (p : ℕ) [Fact p.Prime] (v : k →+* ℂ_[p]) (h : Disk ω a b v) :
    DiskCertificate k l a b α ω p v

/-- Riemann–Roch instruction theorem. -/
structure Claim : Prop where
  general : General
  plus : Plus
  certificate : Certificate

end OAI.NumberTheory.Transcendence.Exponential.RR.F
