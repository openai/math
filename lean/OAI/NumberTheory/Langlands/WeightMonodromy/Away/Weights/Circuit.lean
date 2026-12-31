module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.PeakDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Pulse

/-!
# Arithmetic incidence circuit

Interface to the Frobenius incidence construction. The edges of each walk graph
are marked with primes. Neighbor averages on the walk's own row are exactly
prime band averages (band may depend on the vertex). The shift tracks
along the vertical matches of arithmetic rows, using compatibility with
the integer polynomial in question.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open NumberField RankMotion Real Filter PNT

/-- Growth parameter (~10000th power would be the prime scale). -/
def scale (T : ℝ) : ℕ := ⌈exp (T / 10000)⌉₊

def precision (R T : ℝ) := ⌈R * log (scale T)⌉₊

variable {E : Type} [Field E] [NumberField E]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (c : Codec E K)
    (t : Nat.Primes → 𝓞 E) (I : Type) [Fintype I]
    (L : ℝ)

def square (σ : E →+* ℂ) (q : Nat.Primes) := ‖σ (t q)‖^2

/-- Walk graphs marked by primes; own-row tests are band averages.
All nonzero edges with mark q obey `ok` and log q = (1±δ)T. Each low label stores
arbitrary data of type `Data`. -/
def Polls (δ T : ℝ)
    {n d : ℕ} {V : BandID n d → Type} [∀ b, Fintype (V b)]
    {C : Ac.{0}} [Abel C] [Measured C] {X : C} (chart : Chart X V)
    {Data : Type} (ok : Sigma V → Data → Nat.Primes → Prop) : Prop :=
  ∀ i, ∃ (J : Type) (_ : Fintype J)
      (p : Sigma V → J → ℝ) (mark : Sigma V → J → Nat.Primes)
      (store : J → Data) (η : ℝ),
    η ≤ ((scale T : ℝ)^16)⁻¹ ∧
    Graph η (n * (d + 1)) (blocks chart) p ∧
    (∀ x y, p x y ≠ 0 →
      ok x (store y) (mark x y) ∧ primes.L (mark x y) ∈ Set.Icc ((1-δ)*T) ((1+δ)*T)) ∧
    ∀ j, ∀ v : V (i,j), ∃ s, Band L (timeAt L T j) s ∧
      ∀ w : Nat.Primes → ℝ, ∑ y, p ⟨(i,j),v⟩ y * w (mark ⟨(i,j),v⟩ y) = avg w s

def Circuit (n : ℕ) {d r : ℕ} (s : Shift d r) (ε δ R T : ℝ)
    (req : Need) : Prop :=
  ∃ (C : Ac.{0}) (_ : Abel C) (_ : Measured C) (X : C)
    (V : BandID n d → Type) (_ : ∀ b, Fintype (V b))
    (chart : Chart X V)
    (A : Sigma V → I → Word K (precision R T)),
    req.Ok C ∧ len C X = 1 ∧ Vertical ε chart (tracks s A) ∧
    Polls L δ T chart fun x B q => A x ⬝ᵥ B = c.red _ (t q)

/-- Availability of the arithmetic incidence construction as needed for the pulse method. -/
def Circuits (poly : Polynomial ℤ) : Prop :=
  ∀ {d r : ℕ} (s : Shift d r),
    s.Compatible poly → ∀ (n : ℕ), 2 ≤ n →
      ∀ ε δ R : ℝ, 0 < ε → 0 < δ → 0 < R →
      ∀ᶠ T : ℝ in atTop, ∀ req, Circuit c t I L n s ε δ R T req

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
