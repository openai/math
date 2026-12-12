module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Markings

/-!
# Less required of comparison

Allow a single measurement ultrafilter and possibly no requirement
of standard profile. For requiring comparison as in *Arithmetic estimates* §§6–7.

All credits as in LevelReduction; including adapting Comparison,
MooringsProof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter HodgeBounds MarkedSystems ArithmeticOrbits OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates

variable [Digit] [Arena.Facts] {H : Hall} {J : Type}
    {n : J → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]

/-- As Accord; require floor rubric; maybe don't need profile. -/
structure WeakTestAgreement {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {I D : Type} {P : ℕ → Leaf I}
    (want : Prop) (η : ℝ → ℝ) (lo hi : ℝ) (q : D → Table S n → ℝ)
    (A : Answer S k N P) (x : I → ∀ j, Score S (n j)) : Prop where
  common : ∃ β ∈ Set.Ioo lo hi, ∀ i, (A.tint i).ξ.s = β ∧ (A.tint i).ξ.a = β
  approved : (ComparisonCondition.floor η).approves hi A
  agree (d : D) (i i' : I) :
    q d ((A.tint i).table (x i)) =
    q d ((A.tint i').table (x i'))
  profile : want → ∀ (i : I) (j : J), Standard ((A.tint i).L.state (x i j).diag)

/-- As ComparesAt; at `u`, with mandatory floor but optional profile. -/
def WeakAt (u : Ultrafilter ℕ) (want : Prop) (η : ℝ → ℝ)
    (V : ∀ j, Screen H (n j)) (N : ℕ) : Prop :=
  ∀ {S : Scale ℕ} {k : LogScale S.U}, S.U = u → ArithmeticScale S k →
    ∀ {I : Type} [Finite I] [Nonempty I] {α lo hi : ℝ} {b : ℕ → MarkedOrbitBranch H I},
    Window α lo hi → BranchHeight k (fun i => (b i).toBranch) α → MarkedOrbitBranch.Clusters S.U b →
    ∀ {D : Type} [Finite D] (q : D → Table S n → ℝ),
      (∀ d, Measurement (q d)) →
      ∃ A : Answer S k N (fun i => (b i).leaf),
        WeakTestAgreement want η lo hi q A (fun p j => (V j).score S b (A.pick p))

/-- As LevelComparison, at the fixed range N. -/
def WeakLevelComparison (u : Ultrafilter ℕ) (want : Prop) (η : ℝ → ℝ)
    (V : ∀ j, Screen H (n j)) (N : ℕ) : Prop :=
  ∀ {S : Scale ℕ} {k : LogScale S.U}, S.U = u → ArithmeticScale S k →
    ∀ {I : Type} [Finite I] [Nonempty I] {α lo hi : ℝ} {b : ℕ → MarkedOrbitBranch H I},
    Window α lo hi → Paid (S := S) k α b → MarkedOrbitBranch.Clusters S.U b →
    ∀ {D : Type} [Finite D] (q : D → Table S n → ℝ) (s : PanelSet J),
      s.Finite → Moored V s b → (∀ d, Tests s (q d)) →
      ∃ A : Answer S k N (fun i => (b i).leaf),
        WeakTestAgreement want η lo hi q A (fun p j => (V j).score S b (A.pick p))

variable {u : Ultrafilter ℕ} {want : Prop} {η : ℝ → ℝ} {V : ∀ j, Screen H (n j)} {N : ℕ}

/-- Every instance of comparison here. For reading this evidence we
just need `Accord` to include `WeakTestAgreement`, as is clear from the fields. -/
lemma ComparesAt.weakAt (h : ComparesAt (ComparisonCondition.floor η) V N) (u : Ultrafilter ℕ) (want : Prop) :
    WeakAt u want η V N := by
  intro S k _ tr I _ _ α lo hi b w bill c D _ q tests
  obtain ⟨A,a⟩ := h tr w bill c q tests
  exact ⟨A,a.common,a.approved,a.agree,fun _ => a.profile⟩

lemma Compares.weak (h : Compares (ComparisonCondition.floor η) V) (u : Ultrafilter ℕ) (want : Prop) :
    ∀ᶠ N in atTop, WeakAt u want η V N :=
  h.mono fun _ c => c.weakAt u want

/-- Pin equivalence for weak comparison.

MooringsProof already gives the corresponding statement in the
all-ultrafilters case with profile and a common threshold. Here
use its parts independently and specialize the last step.
-/
theorem weakLevelComparison_iff (d : Dispatch) (m : LevelReduction)
    (vc : ∀ j, Continuous (V j).ρ) :
    WeakLevelComparison u want η V N ↔ WeakAt u want η V N := by
  constructor
  · intro h S k eq tr I _ _ α lo hi b w bill c D _ q tests
    obtain ⟨α',_,w',paid⟩ := m.absorb w bill
    obtain ⟨s,f,t⟩ := (m.support q).mp tests
    obtain ⟨F,fd,i,moored⟩ := (m.safe V vc).pin d b s f
    let b' j := (b j).up d (i j)
    let restrict (j) (p : I) (a : Pick (b' j).leaf p) : Pick (b j).leaf p := ⟨a.aut, a.has⟩
    have c' : MarkedOrbitBranch.Clusters S.U b' := by
      intro U hU
      filter_upwards [c U hU] with j h p a
      exact h (restrict j p a)
    obtain ⟨A,a⟩ := h eq tr w' (b := b') paid c' q s f moored t
    exact ⟨⟨fun p j => restrict _ p (A.pick p j),A.tint⟩,a.common,a.approved,a.agree,a.profile⟩
  · intro h S k eq tr I _ _ α lo hi b w paid c D _ q s f _ t
    refine h eq tr w ?_ c q ((m.support q).mpr ⟨s,f,t⟩)
    obtain ⟨g,hg⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
    obtain ⟨_,sec⟩ := m.central H
    exact blade_of_m1 k _ (((m.cluster sec _ _).mp c).1) (Subtype.val : g → H.A)
      (by simpa using hg) (paid _)

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
