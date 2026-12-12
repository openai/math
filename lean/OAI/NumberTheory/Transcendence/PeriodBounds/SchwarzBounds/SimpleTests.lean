module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PointwiseComparison


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates Filter HodgeBounds MarkedSystems _root_.Topology DigitWindows
open scoped Alphabet

variable [Digit] {S : Scale ℕ} {J : Type} {n : J → Type} [∀ j, Fintype (n j)]

/-- Endpoint bounds at every index. -/
def Gated (S : Scale ℕ) (K : ℕ → Region) : Prop :=
  ∃ c, ∀ i, |S.weight i * ((K i).lo * Real.log Digit.val)| ≤ c ∧
    |S.weight i * ((K i).hi * Real.log Digit.val)| ≤ c

/-- Same operation on both real copies. -/
def ActsOnBothCopies {X Y : Type} {K L : Region}
    (f : CTag X K →+ CTag Y L) : Prop :=
  ∃ g : Columns X K →+ Columns Y L,
    ∀ x b y, f x (y,b) = g (fun i => x (i,b)) y

abbrev ComplexColumnFamily (X : Type) (K : ℕ → Region) :=
  fun i => CTag X (K i)

/-- Short grammar of pp expressions on labels. -/
inductive DoubleExpression (s : PanelSet J) : {X : Type} → [Finite X] →
    {K : ℕ → Region} → [S.Brief K] →
    (∀ t : Table S n, t.C.Obj (ComplexColumnFamily X K)) → Prop where
| read (j : J) {K : ℕ → Region} [S.Brief K] {l r : ℝ} :
    S.Box K l r → Gated S K → (j,K) ∈ s →
      DoubleExpression s (fun t => t.read j K)
| forward {X Y : Type} [Finite X] [Finite Y] {K L : ℕ → Region} [S.Brief K] [S.Brief L]
    {a : ∀ t : Table S n, t.C.Obj (ComplexColumnFamily X K)}
    (f : ∀ i, ComplexColumnFamily X K i →+ ComplexColumnFamily Y L i) :
    DoubleExpression s a → Gated S L → (∀ i, ActsOnBothCopies (f i)) →
      DoubleExpression s (fun t => t.C.forward f (a t))
| back {X Y : Type} [Finite X] [Finite Y] {K L : ℕ → Region} [S.Brief K] [S.Brief L]
    {a : ∀ t : Table S n, t.C.Obj (ComplexColumnFamily X K)}
    (f : ∀ i, ComplexColumnFamily Y L i →+ ComplexColumnFamily X K i) :
    DoubleExpression s a → Gated S L → (∀ i, ActsOnBothCopies (f i)) →
      DoubleExpression s (fun t => t.C.back f (a t))
| many {T X Y : Type} [Finite T] [Nonempty T] [Finite X] [Finite Y]
    {K L : ℕ → Region} [S.Brief K] [S.Brief L]
    {a : ∀ t : Table S n, t.C.Obj (ComplexColumnFamily X K)}
    (f : ∀ i, T → ComplexColumnFamily Y L i →+ ComplexColumnFamily X K i) :
    DoubleExpression s a → Gated S L → (∀ i j, ActsOnBothCopies (f i j)) →
      DoubleExpression s (fun t =>
        t.C.back (fun i => AddMonoidHom.pi (f i)) (t.C.packPi fun _ : T => a t))

/-- Measurement the size of a DoubleExpression. -/
inductive DoubleMeasurement (s : PanelSet J) : (Table S n → ℝ) → Prop where
| size {X : Type} [Finite X] {K : ℕ → Region} [S.Brief K]
    {a : ∀ t : Table S n, t.C.Obj (ComplexColumnFamily X K)} :
    DoubleExpression s a → DoubleMeasurement s (fun t => t.C.size (a t))

/-- These are pp queries, supported on the panels here. -/
def DoubleTestCriterion : Prop :=
  ∀ [Digit] {S : Scale ℕ} {J : Type} {n : J → Type} [∀ j, Fintype (n j)]
    {s : PanelSet J} {q : Table S n → ℝ},
    DoubleMeasurement s q → Measurement q ∧ Tests s q

variable {H : Hall} {I τ : Type}

/-- Price with a multiplicative overhead. -/
def MarkedOrbitBranch.Funded [Fintype τ] (b : MarkedOrbitBranch H I) (v : τ → H.A) (α D k : ℝ) : Prop :=
  D * (1 + Arith.affineHeight (b.pt ∘ v) + Real.log k) ≤ b.leaf.δ * k ^ α

variable [∀ j, DecidableEq (n j)] [Arena.Facts]

/-- Variant of `FullAt` using just these questions, for just one
window and packet index type, charging a fixed overhead. Only
the scales in the schedule matter to the choice of filter. -/
def DoubleComparisonAt (η : ℝ → ℝ) (V : ∀ j, Screen H (n j)) (N : ℕ)
    (I : Type) [Finite I] [Nonempty I] (α lo hi : ℝ) : Prop :=
  ∀ {τ : Type} [Fintype τ] (v : τ → H.A), Algebra.adjoin H.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 H.zero, ∃ r D, 1 ≤ D ∧
    ∃ u : (ℕ → ℝ) → Ultrafilter ℕ, (∀ t, (u t : Filter ℕ) ≤ atTop) ∧
      ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch H I},
      Scheduled (u k.height) v α U r S k b →
      (∀ i, (b i).Funded v α D (k.height i)) →
      ∀ {T : Type} [Finite T] (q : T → Table S n → ℝ) (s : PanelSet J),
        s.Finite → (∀ d, DoubleMeasurement s (q d)) →
        ∃ A : Answer S k N (fun i => (b i).leaf),
          WeakTestAgreement False η lo hi q A (fun p j => (V j).score S b (A.pick p))

lemma FullAt.duo [Finite I] [Nonempty I] {α lo hi : ℝ} {u : Ultrafilter ℕ}
    {η : ℝ → ℝ} {V : ∀ j, Screen H (n j)} {N : ℕ}
    (h : FullAt u False η V N) (comp : DoubleTestCriterion) (hu : (u : Filter ℕ) ≤ atTop)
    (w : Window α lo hi) :
    DoubleComparisonAt η V N I α lo hi := by
  intro τ _ v hv
  obtain ⟨U,hU,r,c⟩ := h I w v hv
  refine ⟨U,hU,r,1,le_rfl,fun _ => u,fun _ => hu,?_⟩
  intro S k b sch _ T _ q s _ query
  exact c sch q (fun d => (comp (query d)).1)

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
