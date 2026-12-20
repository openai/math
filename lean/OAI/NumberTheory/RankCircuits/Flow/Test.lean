module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

/-- The available probe types, with their value groups. -/
structure Ports where
  Label : Type 1
  Val : Label → Type
  [group (p) : AddCommGroup (Val p)]

attribute [instance] Ports.group

inductive Band (P : Ports)
  | exact (A : Type)
  | probe (p : P.Label)

@[reducible] def Band.Val {P} : Band P → Type
  | .exact A => A
  | .probe p => P.Val p

structure Read (P : Ports) (Ω : Type) where
  depth : ℝ
  band : Band P
  fn : Ω → band.Val

/-- Test requests combined by multiset sum. -/
def Test (P : Ports) (Ω : Type) := Multiset (Read P Ω)

variable {P : Ports} {Ω X Y : Type}

@[inline] def Read.exact {A : Type} (d : ℝ) (f : Ω → A) : Read P Ω :=
  ⟨d, .exact A, f⟩

@[inline] def Read.probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Read P Ω :=
  ⟨d, .probe p, f⟩

@[inline] def Read.pull (r : Read P Ω) (f : X → Ω) : Read P X :=
  ⟨r.depth, r.band, r.fn ∘ f⟩

@[inline] def Read.retime (r : Read P Ω) (h : ℝ → ℝ) : Read P Ω :=
  ⟨h r.depth, r.band, r.fn⟩

namespace Test

instance : AddCommMonoid (Test P Ω) := inferInstanceAs (AddCommMonoid (Multiset _))
instance : Membership (Read P Ω) (Test P Ω) := inferInstanceAs (Membership _ (Multiset _))
instance : Singleton (Read P Ω) (Test P Ω) := inferInstanceAs (Singleton _ (Multiset _))

def reads (T : Test P Ω) : Multiset (Read P Ω) := T

@[inline] def exact {A : Type} (d : ℝ) (f : Ω → A) : Test P Ω := {Read.exact d f}

@[inline] def probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Test P Ω :=
  {Read.probe d p f}

def pull (T : Test P Ω) (f : X → Ω) : Test P X := T.reads.map (·.pull f)
def retime (T : Test P Ω) (h : ℝ → ℝ) : Test P Ω := T.reads.map (·.retime h)
def shift (T : Test P Ω) (t : ℝ) : Test P Ω := T.retime (· + t)

def Bounded (T : Test P Ω) (d : ℝ) : Prop := ∀ r ∈ T, r.depth ≤ d

/-! Recoverability

Each test T generates:
* exact information at depth d, i.e. a relation by agreement on all exact
reads at depth ≥ d;
* probes known at d, formed by combining given probes and exact information
at depth ≥ d, allowing subtraction in each probe value group.
-/

def Agree (T : Test P Ω) (d : ℝ) (a b : Ω) : Prop :=
  ∀ ⦃e⦄, d ≤ e → ∀ ⦃A⦄ ⦃f : Ω → A⦄, Read.exact e f ∈ T → f a = f b

def Determines (T : Test P Ω) (d : ℝ) (f : Ω → X) : Prop :=
  ∀ ⦃a b⦄, T.Agree d a b → f a = f b

inductive Can (T : Test P Ω) : Read P Ω → Prop
  | determined {r} : T.Determines r.depth r.fn → Can T r
  | givenProbe {d e p f} : d ≤ e → Read.probe e p f ∈ T → Can T (.probe d p f)
  | subProbe {d p f g} :
      Can T (.probe d p f) → Can T (.probe d p g) → Can T (.probe d p (f - g))

instance : LE (Test P Ω) := ⟨fun S T ↦ ∀ ⦃r⦄, r ∈ S → T.Can r⟩

/-- A convenient intrinsic notion of additivity of tests. -/
def Additive [AddCommGroup X] (T : Test P X) : Prop :=
  T.pull (fun p : X × X ↦ p.1 - p.2) ≤ T.pull Prod.fst + T.pull Prod.snd

end Test
end OAI.NumberTheory.RankCircuits.Flow
