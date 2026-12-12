module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.PNat.Basic

/-!
# Scalar Puiseux and height principle: statement

*Arithmetic estimates*, H.7 and §11. This interface handles both the ordinary
centers (including a vertex) and cusp centers, and allows movement in
the affine base or no such movement. The two Puiseux variable slots are:
true for movement (`s`), false for a local root of the distance to
the moving center. In the estimates, slopes are charged on ordinary,
not root-variable, exponents.

Heights are stated using embeddings of qbar at each rational place.
See `Arith.Emb` for adelic averaging. No Galois invariance of
data across embeddings is assumed.

The radius lemma H.13 itself does not refer to this global geometry.
It concerns an arbitrary marked torsor on a punctured rigid disk;
see PuiseuxBounds.Punctured.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Arith VolumeComparison MarkedSystems

/-- Pair indexed by Bool, movement then line root. -/
def pair {X : Sort*} (s z : X) (i : Bool) : X := if i then s else z

variable {A : Type} [CommRing A]

/-- An actual complex disk along the movement direction. -/
structure Disk (m : Option (Sheet A)) (b : A →+* ℂ) (a : ℝ)
    (y : ℂ → A →+* ℂ) : Prop where
  pos : 0 < a
  zero : y 0 = b
  moves {s : ℂ} : ‖s‖ < a → Sheet.Moves m b (y s) s
  diff (x : A) {s : ℂ} : ‖s‖ < a → DifferentiableAt ℂ (fun t => y t x) s

/-- The conditions specifying the movement as a formal power series.
There are no negative exponents, nor any dependence on the other variable. -/
structure Motion (m : Option (Sheet A)) (b : A →+* qbar)
    (g : A →+* Puiseux Bool qbar) : Prop where
  moves : Sheet.Moves m (HahnSeries.C.comp b) g (HahnSeries.single (pair 1 0) 1)
  coeff_zero (x : A) : (g x).coeff 0 = b x
  support (x : A) : ∀ i ∈ (g x).support, 0 ≤ i true ∧ i false = 0

open Classical in
/-- Choose the formal movement (with a fallback to make a total definition).
See `Principle`. -/
def gx (m : Option (Sheet A)) (b : A →+* qbar) : A →+* Puiseux Bool qbar :=
  if h : ∃ g, Motion m b g then h.choose else HahnSeries.C.comp b

/-- At the base point the center avoids the punctures (except
the named one in the cusp case). -/
def Clear (C : PuncturedLineData A) (c : A) (b : A →+* qbar) : Prop :=
  ∀ d ∈ C.holes, c ≠ d → b c ≠ b d

/-- A convenient sufficient root exponent. -/
def Pitch (C : PuncturedLineData A) (c : A) (G : Type) (e : ℕ+) : Prop :=
  c ∈ C.holes → Nat.card G ∣ e.val

/-- One formal sheet above
`w = (moving center) + (line root)^e`. -/
structure IsVoice (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A)
    (b : A →+* qbar) {G : Type} [Group G] (F : Torsor C.B G)
    (e : ℕ+) (χ : F →+* Puiseux Bool qbar) : Prop where
  base (x : A) : χ (algebraMap C.B F (algebraMap A C.B x)) = gx m b x
  line : χ (algebraMap C.B F C.w) =
    gx m b c + HahnSeries.single (pair 0 (e.val : ℤ)) 1

/-- All coefficients in one number field. -/
def NF {B : Type} [CommRing B] (g : B →+* Puiseux Bool qbar) : Prop :=
  ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
    ∀ x i, (g x).coeff i ∈ K

/-- Compatibility with a fixed lower level. -/
def Reduces {R G G₀ : Type} [CommRing R] [Group G] [Group G₀]
    (p : ℕ) (F : Torsor R G) (F₀ : Torsor R G₀) : Prop :=
  ∃ r : G →* G₀, Function.Surjective r ∧ IsPGroup p r.ker ∧ Nonempty (TorsorMap r F F₀)

/-! ### Local rates -/

/-- Cost of a number. -/
def fee (v : Emb qbar) (x : qbar) : ℝ :=
  Real.log (max 1 (v.abv x))

/-- Contribution at the base. Besides a constant, this uses heights of
the `b`-values of finitely many regular functions on the base. -/
def start (T : Finset A) (b : A →+* qbar) (v : Emb qbar) : ℝ :=
  v.arch 1 + ∑ x ∈ T, fee v (b x)

/-- Contribution at the center from the distances to the punctures. -/
def chord (C : PuncturedLineData A) (c : A) (b : A →+* qbar) (v : Emb qbar) : ℝ :=
  ∑ d ∈ C.holes, fee v ((b c - b d)⁻¹)

/-- Rate, up to a bounded factor. At infinity with no movement
there is no need to charge the `b`-values: this is important if the
geometric convergence data are not over a compact in the affine base. -/
def rate (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A)
    (T : Finset A) (b : A →+* qbar) (G : Type) (v : Emb qbar) : ℝ :=
  (if m.isNone && v.base.isNone then v.arch 1 else start T b v) +
    chord C c b v + fee v ((Nat.card G : qbar)⁻¹)

/-- Ordinary total exponent (both variables). -/
def weight (e : ℕ+) (i : Bool → ℤ) : ℝ :=
  (i true : ℝ) + (i false : ℝ) / e.val

/-! ### The principle -/

structure MotionLaws (A : Type) [CommRing A] [Algebra ℚ A]
    (m : Option (Sheet A)) : Prop where
  spec (b : A →+* qbar) : Motion m b (gx m b)
  still (he : m = none) (b : A →+* qbar) (x : A) :
    gx m b x = HahnSeries.C (b x)
  algebraic (b : A →+* qbar) {x : A} (h : IsAlgebraic ℚ x) :
    gx m b x = HahnSeries.C (b x)
  nf (b : A →+* qbar) : NF (gx m b)
  arch {b : A →+* qbar} {σ : qbar →+* ℂ} {a : ℝ} {y : ℂ → A →+* ℂ}
      (h : Disk m (σ.comp b) a y) {s : ℂ} (hs : ‖s‖ < a) (z : ℂ) (x : A) :
    Puiseux.Absolute σ (pair s z) (gx m b x) ∧ Puiseux.eval σ (pair s z) (gx m b x) = y s x
  height (x : A) : ∃ (N : ℕ) (T : Finset A), ∀ (b : A →+* qbar) (v : Emb qbar) (i : Bool → ℤ),
    v.abv ((gx m b x).coeff i) ≤ Real.exp (N * start T b v * (1 + (i true : ℝ)))

structure VoiceLaws (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A)
    (b : A →+* qbar) {G : Type} [Group G] (F : Torsor C.B G) (e : ℕ+) : Prop where
  exists_voice : ∃ χ, IsVoice m C c b F e χ
  nf {χ} (h : IsVoice m C c b F e χ) : NF χ
  support {χ} (h : IsVoice m C c b F e χ) (x : F) :
    ∀ i ∈ (χ x).support,
      0 ≤ i true ∧ (m = none → i true = 0) ∧ (c ∉ C.holes → 0 ≤ i false)

/-- Uniform slope, allowing arbitrarily small positive slack.

Here only the offset (`B`) needs to depend on the element of the torsor
algebra: e.g., convergence assertions will work without first fixing `x`.

The quantified order is important: the control (`N`, `T`) may depend
on the lower level and the center but *not* the level being estimated
nor the base point. -/
def VoiceHeight (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A)
    (p : ℕ) {G₀ : Type} [Group G₀] (F₀ : Torsor C.B G₀) : Prop :=
  ∃ (N : ℕ) (T : Finset A),
    ∀ (b : A →+* qbar), Clear C c b →
      ∀ {G : Type} [Group G] [Finite G] (F : Torsor C.B G), Reduces p F F₀ →
      ∀ (e : ℕ+), Pitch C c G e →
      ∀ {χ}, IsVoice m C c b F e χ →
      ∀ (x : F) (δ : Option Nat.Primes → ℝ), (∀ w, 0 < δ w) → Summable δ →
      ∃ B : Emb qbar → ℝ, (∀ v, 0 ≤ B v) ∧ Emb.light B ∧
        ∀ (v : Emb qbar) i, v.abv ((χ x).coeff i) ≤
          Real.exp (B v + (N * rate m C c T b G v + δ v.base) * weight e i)

structure Principle : Prop where
  motion {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) : MotionLaws A m
  voice {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) {C : PuncturedLineData A} {c : A}
    {b : A →+* qbar} (h : Clear C c b)
    {G : Type} [Group G] [Finite G] (F : Torsor C.B G) {e : ℕ+}
    (he : Pitch C c G e) : VoiceLaws m C c b F e
  height {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) {C : PuncturedLineData A} (c : A)
    {p : ℕ} (hp : Nat.Prime p) {G₀ : Type} [Group G₀] [Finite G₀]
    (F₀ : Torsor C.B G₀) : VoiceHeight m C c p F₀

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
