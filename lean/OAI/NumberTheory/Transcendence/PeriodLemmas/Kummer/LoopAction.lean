module

public import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

/-!
# Arithmetic action on loops & paths: Kummer image

*Schanuel's conjecture* §3 (OpenAI), `density`, **`Density`** below.
Around the orbit computation of the release proof; for the actual proof of
Schanuel we're reusing our previous variant, so 3.1 can be read independently.

We write Γ directly in affine coordinates. Base is an irreducible scheme X
locally of finite type over ℚ; Γ uses the *actual arithmetic paths*. Here is
the theorem for Γ given by the Tate (loop) and root (path) actions.
That these are actually the matrices in loop, path bases of integral relative
homology after completion (comparison) will be established separately.

For transport between points we use the same conventions. Cf. `OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter`,
`EtRoot`, and `OAI.NumberTheory.Transcendence.Schanuel.Kummer` (transport by field changes).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer

open _root_.AlgebraicGeometry CategoryTheory Curves Curves.Paths OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

/-- Positive loop period. -/
def tau : ℂ := 2 * Real.pi * Complex.I

section Bases
variable (p : ℕ) [Fact p.Prime]

def fraction (n : ℕ) (c : ℂ) : ℂ := Complex.exp (c / (p : ℂ) ^ n)

def twist (n : ℕ) (b : ℤ_[p]) : ℂ :=
  fraction p n tau ^ (PadicInt.toZModPow n b).val

variable {A : Type} [CommRing A] [Algebra ℚ A] {x z : (Sp A).pt ℂ}

/-- The scaling coordinate. -/
abbrev scale (w : ComplexEtalePath x z) : ℤ_[p]ˣ :=
  pullback p (Sp.map (algebraMap ℚ A)) w

def cover (y : Aˣ) (n : ℕ) : EtRoot A :=
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ⟨p ^ n, by positivity, y, y.isUnit, by
    rw [← map_natCast (algebraMap ℚ A)]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).map _⟩

variable [IsDomain A]

/-- At each level, transport the root selected by `c`; get the root
selected by `d`, times ζ to the power b. -/
def Traces (y : Aˣ) (c d : ℂ) (w : ComplexEtalePath x z) (b : ℤ_[p]) : Prop :=
  ∀ n, (cover p y n).Moves w (fraction p n c) (fraction p n d * twist p n b)

/-- The translation coordinate, used when marked by logs (`c` at `x`, `d` at `z`).
Unspecified input behavior otherwise. -/
def shift (y : Aˣ) (c d : ℂ) (w : ComplexEtalePath x z) : ℤ_[p] :=
  Classical.epsilon (Traces p y c d w)

end Bases

/-! ## Hull in affine-group coordinates -/

section Hull
variable {ι A : Type} [Fintype ι] [CommRing A]

def Marked (y : ι → Aˣ) (ℓ : ι → ℂ) (x : (Sp A).pt ℂ) : Prop :=
  ∀ i, Complex.exp (ℓ i) = x.toRingHom (y i)

def TorsionRow (y : ι → Aˣ) (t : ι → ℤ) : Prop :=
  IsOfFinOrder (∏ i, y i ^ t i)

def RowRatio (ℓ : ι → ℂ) (t : ι → ℤ) (r : ℚ) : Prop :=
  ∑ i, (t i : ℂ) * ℓ i = r * tau

/-- The rational equations cutting out H in M. -/
def Equations {Ω : Type} [Field Ω] (y : ι → Aˣ) (ℓ : ι → ℂ)
    (a : Ω) (b : ι → Ω) : Prop :=
  ∀ t : ι → ℤ, TorsionRow y t →
    ∀ r : ℚ, RowRatio ℓ t r → ∑ i, (t i : Ω) * b i = r * (a - 1)

def pairCoords {Ω : Type} (a : Ω) (b : ι → Ω) : Option ι → Ω := fun i => i.elim a b

section Gamma

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ A] [IsDomain A]
variable {X : Scheme.{0}} (f : X ⟶ Sp A)

/-- For viewing affine-group coordinates of loops in a field Ω over ℚₚ. -/
def coords (y : ι → Aˣ) (ℓ : ι → ℂ) {Ω : Type} [Field Ω] (e : ℚ_[p] →+* Ω)
    {x : (Sp A).pt ℂ} (w : ComplexEtalePath x x) : Option ι → Ω :=
  pairCoords (e (scale p w).val) fun i => e (shift p (y i) (ℓ i) (ℓ i) w)

def gamma (x : X.pt ℂ) (y : ι → Aˣ) (ℓ : ι → ℂ) {Ω : Type} [Field Ω]
    (e : ℚ_[p] →+* Ω) (w : ComplexEtalePath x x) : Option ι → Ω :=
  coords p y ℓ e (x := f.pt x) ((EtSite.map f).sendPath w)

end Gamma

end Hull

/-!
## Kummer image

HasReturnPackets X with a dominant map f to an affine base Spec A carrying
the units (e.g. take global sections
for an integral X). Thus relations up to torsion over A. This
also makes persistence immediate by composition.

Use any basepoint and logs. Ratios for relation rows are rational
and stay the same on a continuous logarithm branch. In (a,b)
coordinates, a ≠ 0, we give the hull equality pointwise by a
biconditional for polynomial vanishing; can work over any extension
field. In particular this is also invariant throughout the chart
in marked coordinates.
-/

structure Density : Prop where
  ratio {A : Type} [CommRing A] {ι : Type} [Fintype ι]
      {y : ι → Aˣ} {ℓ : ι → ℂ} {t : ι → ℤ} {x : (Sp A).pt ℂ}
      (mark : Marked y ℓ x) (row : TorsionRow y t) :
      ∃! r : ℚ, RowRatio ℓ t r
  same {A : Type} [CommRing A] {ι : Type} [Fintype ι]
      {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
      (y : ι → Aˣ) (ℓ : U → ι → ℂ) (hc : Continuous ℓ) (x : U → (Sp A).pt ℂ)
      (mark : ∀ u, Marked y (ℓ u) (x u))
      (t : ι → ℤ) (row : TorsionRow y t) (r : ℚ) (u v : U) :
      RowRatio (ℓ u) t r → RowRatio (ℓ v) t r

  hull (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℚ A] [IsDomain A]
      {X : Scheme.{0}} [IrreducibleSpace X]
      (base : X ⟶ Sp ℚ) [LocallyOfFiniteType base]
      (f : X ⟶ Sp A) [IsDominant f] (x : X.pt ℂ)
      {ι : Type} [Fintype ι] (y : ι → Aˣ) (ℓ : ι → ℂ) (mark : Marked y ℓ (f.pt x))
      {Ω : Type} [Field Ω] [CharZero Ω] (e : ℚ_[p] →+* Ω) (a : Ω) (b : ι → Ω) (ha : a ≠ 0) :
      Equations y ℓ a b ↔
        ∀ P : MvPolynomial (Option ι) Ω,
          (∀ w, MvPolynomial.eval (gamma p f x y ℓ e w) P = 0) →
            MvPolynomial.eval (pairCoords a b) P = 0

end OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer
