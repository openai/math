module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.FixedLevels
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.FieldExtension


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open HodgeBounds MarkedSystems ArithmeticOrbits OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates Matrix Filter _root_.Topology
open scoped Alphabet

variable {H : Hall} {J I : Type}

/-- Using a central marking (only requires continuity at the anchor). -/
structure Central (s : H.Pt → H.Mark) : Prop where
  continuous : ContinuousAt s H.a
  section_ : Function.RightInverse s H.loc
  zero : s H.a = H.zero

def MarkedOrbitBranch.up (b : MarkedOrbitBranch H I) (d : Dispatch) {F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F] (h : b.leaf.D ≤ F) : MarkedOrbitBranch H I where
  toBranch := b.toBranch.extend d h
  x := b.x
  y i τ := b.y i ⟨τ.val.comp (IntermediateField.inclusion h).toRingHom, τ.property⟩
  loc_x := b.loc_x
  loc_y _ p := b.loc_y ⟨p.aut,p.has⟩

/-- Support masks restricting the available reads in expressions. -/
abbrev PanelSet (J : Type) := Set (J × (ℕ → Region))

variable {n : J → Type} [∀ j, Fintype (n j)] [Digit] {S : Scale ℕ}

inductive Uses (s : PanelSet J) : (X : ℕ → Type) →
    [∀ i, Alphabet (X i)] → [∀ i, AddCommGroup (X i)] → [S.Narrow X] →
    (∀ t : Table S n, t.C.Obj X) → Prop where
| cold {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] :
    Few S X → Uses s X (fun _ => ⊥)
| hot {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] :
    Few S X → Uses s X (fun _ => ⊤)
| read (j : J) {K : ℕ → Region} [S.Brief K] {l r : ℝ} :
    S.Box K l r → (j,K) ∈ s → Uses s _ (fun t => t.read j K)

inductive Tests (s : PanelSet J) : (Table S n → ℝ) → Prop where
| size {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    {a : ∀ t : Table S n, t.C.Obj X} :
    DigitWindows.PP Table.C (Uses s) a → Tests s (fun t => t.C.size (a t))

variable [∀ j, DecidableEq (n j)]

/-- Pins for all tests on the schedule. -/
def Moored (V : ∀ j, Screen H (n j)) (s : PanelSet J) (b : ℕ → MarkedOrbitBranch H I) : Prop :=
  ∀ ⦃j K⦄, (j,K) ∈ s → ∀ i, PinnedOnRegion (V j) (b i) (K i)

/-- Require comparison only at pinned levels, with exact eventual packet test. -/
def LevelComparison [Arena.Facts] (η : ℝ → ℝ) (V : ∀ j, Screen H (n j)) : Prop :=
  ∀ᶠ N in atTop,
    ∀ {S : Scale ℕ} {k : LogScale S.U}, ArithmeticScale S k →
    ∀ {I : Type} [Finite I] [Nonempty I] {α lo hi : ℝ} {b : ℕ → MarkedOrbitBranch H I},
    Window α lo hi → Paid (S := S) k α b → MarkedOrbitBranch.Clusters S.U b →
    ∀ {D : Type} [Finite D] (q : D → Table S n → ℝ) (s : PanelSet J),
      s.Finite → Moored V s b → (∀ d, Tests s (q d)) →
      ∃ A : Answer S k N (fun i => (b i).leaf),
        Accord (ComparisonCondition.floor η) lo hi q A (fun p j => (V j).score S b (A.pick p))

/-- Central markings can always be supplied. On branches returning
to the anchor, clustering for a marking is precisely agreement at the
returns with a central marking, eventually. -/
structure Centering : Prop where
  central (H : Hall) : ∃ s : H.Pt → H.Mark, Central s
  fill {H : Hall} {s : H.Pt → H.Mark} (h : Central s) {I : Type} (b : Branch H I)
    (x : H.Mark) (hx : H.loc x = b.pt) :
    ∃ t : MarkedOrbitBranch H I, t.toBranch = b ∧ t.x = x ∧
      ∀ i (p : Pick t.leaf i), t.plays p = s (t.returnPt p.has)
  cluster {H : Hall} {s : H.Pt → H.Mark} (h : Central s) {I : Type} (u : Ultrafilter ℕ)
    (b : ℕ → MarkedOrbitBranch H I) :
    MarkedOrbitBranch.Clusters u b ↔ Branch.Returns u (fun i => (b i).toBranch) ∧
      (∀ᶠ i in u, ∀ j (p : Pick (b i).leaf j), (b i).plays p = s ((b i).returnPt p.has))

structure LevelComparisonRules [Arena.Facts] (V : ∀ j, Screen H (n j)) : Prop where
  unique {I : Type} {b : ℕ → MarkedOrbitBranch H I} {s : PanelSet J} (m : Moored V s b)
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} (t : Tint S k N)
    {q : Table S n → ℝ} (test : Tests s q)
    {j} (p p' : ∀ i, Pick (b i).leaf j) (h : ∀ i, (p i).site = (p' i).site) :
    q (t.table (fun j => (V j).score S b p)) = q (t.table (fun j => (V j).score S b p'))
  pin (d : Dispatch) {I : Type} (b : ℕ → MarkedOrbitBranch H I) (s : PanelSet J) (f : s.Finite) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ)
      (_ : ∀ i, FiniteDimensional ℚ (F i)) (h : ∀ i, (b i).leaf.D ≤ F i),
      Moored V s (fun i => (b i).up d (h i))
  compared (η : ℝ → ℝ) :
    LevelComparison η V ↔ Compares (ComparisonCondition.floor η) V

/-- Backing packet conventions. -/
structure LevelReduction : Prop extends Centering where
  absorb {S : Scale ℕ} {k : LogScale S.U} {α lo hi : ℝ} (w : Window α lo hi)
    {H : Hall} {I : Type} {b : ℕ → MarkedOrbitBranch H I}
    (bill : BranchHeight k (fun i => (b i).toBranch) α) :
    ∃ α' > α, Window α' lo hi ∧ Paid (S := S) k α' b
  support [Digit] {J D : Type} {n : J → Type} [∀ j, Fintype (n j)] [Finite D]
    {S : Scale ℕ} (q : D → Table S n → ℝ) :
    (∀ d, Measurement (q d)) ↔ ∃ s : PanelSet J, s.Finite ∧ ∀ d, Tests s (q d)
  safe [Digit] [Arena.Facts] {H : Hall} {J : Type} {n : J → Type}
    [∀ j, DecidableEq (n j)] [∀ j, Fintype (n j)]
    (V : ∀ j, Screen H (n j)) (h : ∀ j, Continuous (V j).ρ) :
    LevelComparisonRules V

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
