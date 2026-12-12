module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current

open Module

/-- A representation by operators. -/
structure Model (L : Type) where
  V : Type
  [add : AddCommGroup V]
  [modC : Module ℂ V]
  act : L → End ℂ V

attribute [instance] Model.add Model.modC

/-- A family over a polynomial ring. -/
structure Family (L σ : Type) where
  V : Type
  [add : AddCommGroup V]
  [modC : Module ℂ V]
  [poly : Module (MvPolynomial σ ℂ) V]
  [tower : IsScalarTower ℂ (MvPolynomial σ ℂ) V]
  act : L → End (MvPolynomial σ ℂ) V

attribute [instance] Family.add Family.modC Family.poly Family.tower

variable {L σ : Type}

namespace Model

variable (D M : Model L)

def word (w : List L) : End ℂ D.V :=
  (w.map D.act).prod

def trace (w : List L) : ℂ :=
  LinearMap.trace ℂ D.V (D.word w)

def Stable (N : Submodule ℂ M.V) : Prop :=
  ∀ (l) (x), x ∈ N → M.act l x ∈ N

/-- Any subquotient; used with D simple. -/
def Occurs : Prop :=
  ∃ (N : Submodule ℂ M.V) (h : M.Stable N) (f : N →ₗ[ℂ] D.V),
    Function.Surjective f ∧
    ∀ (l) (x : N), f ⟨M.act l x, h l x x.property⟩ = D.act l (f x)

/-- Test models: nontrivial finite-dimensional simple. -/
structure Simple : Prop where
  finite : FiniteDimensional ℂ D.V
  active : ∃ l, D.act l ≠ 0
  irr (N) : D.Stable N → N = ⊥ ∨ N = ⊤

end Model

namespace Family

local notation "P" => MvPolynomial σ ℂ
variable (M M₀ : Family L σ)

abbrev Coherent : Prop := Module.Finite P M.V

def Subquotient : Prop :=
  ∃ (N : Submodule P M₀.V)
    (h : ∀ (l) (x), x ∈ N → M₀.act l x ∈ N)
    (f : N →ₗ[P] M.V), Function.Surjective f ∧
    ∀ (l) (x : N), f ⟨M₀.act l x, h l x x.property⟩ = M.act l (f x)

/-- Kernel of a jet, with positive `b` for a jet of order `b - 1`. -/
def vanishes (t : σ → ℂ) (b : ℕ) : Submodule P M.V :=
  (RingHom.ker (MvPolynomial.aeval t : P →ₐ[ℂ] ℂ)) ^ b • (⊤ : Submodule P M.V)

lemma vanishes_stable (t b l) :
    M.vanishes t b ≤ (M.vanishes t b).comap (M.act l) := by
  apply Submodule.map_le_iff_le_comap.mp
  unfold vanishes
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- Fiber at a point. -/
def fiber (t : σ → ℂ) : Model L where
  V := M.V ⧸ M.vanishes t 1
  act l := ((M.vanishes t 1).mapQ _ (M.act l)
    (vanishes_stable M t 1 l)).restrictScalars ℂ

def Label (t : σ → ℂ) (D : Model L) : Prop :=
  D.Simple ∧ D.Occurs (M.fiber t)

end Family

/-- The finite jet conclusion. Finite indexing, arbitrary finite coordinate sets.
For each component, the finitely many matching points and one jet exponent
will suffice. -/
def Conclusion {ι : Type} {S : ι → Type} (M : ∀ i, Family L (S i)) : Prop :=
  ∀ (D : Model L), D.Simple →
  ∀ (N : Submodule ℂ (∀ i, (M i).V))
    (hN : ∀ (l : L) (x : N), (fun i => (M i).act l (x.val i)) ∈ N)
    (φ : N →ₗ[ℂ] D.V),
    (∀ (l : L) (x : N), φ ⟨_, hN l x⟩ = D.act l (φ x)) →
    ∃ (b : ι → ℕ) (p : ∀ i, Set (S i → ℂ)),
      (∀ i, 0 < b i ∧ (p i).Finite ∧ ∀ t ∈ p i, D.Occurs ((M i).fiber t)) ∧
      ∀ x : N, (∀ i, ∀ t ∈ p i, x.val i ∈ (M i).vanishes t (b i)) → φ x = 0

/-- **Price:** finite polynomial tests generate, with coefficients in
traces of operators on the model. -/
def Price (label : (σ → ℂ) → Model L → Prop) : Prop :=
  ∃ u : Finset (MvPolynomial σ ℂ), ∀ r : MvPolynomial σ ℂ,
    ∃ c : MvPolynomial σ ℂ → MvPolynomial (List L) ℂ,
    ∀ t D, label t D →
    MvPolynomial.eval t r =
      ∑ p ∈ u, MvPolynomial.eval D.trace (c p) * MvPolynomial.eval t p

/-- One possible local tariff. A scaling match will say the would-be trace
on the scaled label matches a known rational expression, after clearing. -/
structure Ticket (L σ : Type) where
  q : MvPolynomial σ ℂ
  p : MvPolynomial σ ℂ
  w : List L
  n : ℕ
  pos : 0 < n

def Ticket.Match (k : Ticket L σ) (t : σ → ℂ) (D : Model L) (s : ℂ) : Prop :=
  MvPolynomial.eval (s • t) k.q =
    MvPolynomial.eval (s • t) k.p * (s ^ k.n * D.trace k.w)

/-- Criterion for price on labels. Around each nonzero test point, a
finite deck of tickets, each with q nonzero there; and for every label,
at any scaling some ticket delivers the match. -/
def Tariff (label : (σ → ℂ) → Model L → Prop) : Prop :=
  ∀ z : σ → ℂ, z ≠ 0 →
  ∃ deck : Set (Ticket L σ), deck.Finite ∧
    (∀ k ∈ deck, MvPolynomial.eval z k.q ≠ 0) ∧
    ∀ t D, label t D → ∀ s : ℂ, s ≠ 0 → ∃ k ∈ deck, k.Match t D s

/-- Assembly node (algebra mechanism). -/
structure Delivery : Prop where
  inheritLabels {L σ : Type} [Finite σ]
    (M M₀ : Family L σ) :
    M₀.Coherent → M.Subquotient M₀ →
    M.Coherent ∧ ∀ t D, M.Label t D → M₀.Label t D
  jet {L ι : Type} [Finite ι] (S : ι → Type) [∀ i, Finite (S i)]
    (M : ∀ i, Family L (S i)) :
    (∀ i, (M i).Coherent) → (∀ i, Price (M i).Label) → Conclusion M

variable {label larger : (σ → ℂ) → Model L → Prop}

lemma Price.mono (h : Price larger)
    (hsub : ∀ t D, label t D → larger t D) : Price label := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun r => (hu r).imp fun _ hc t D h => hc t D (hsub t D h)⟩

lemma Tariff.mono (h : Tariff larger)
    (hsub : ∀ t D, label t D → larger t D) : Tariff label := by
  intro z hz
  obtain ⟨deck, hd, hq, hm⟩ := h z hz
  exact ⟨deck, hd, hq, fun t D h => hm t D (hsub t D h)⟩

/-- Tariffs on finitely many label subfamilies covering ours. -/
lemma Tariff.cover {I : Type*} [Finite I]
    (sub : I → (σ → ℂ) → Model L → Prop)
    (hs : ∀ i, Tariff (sub i))
    (hc : ∀ t D, label t D → ∃ i, sub i t D) : Tariff label := by
  intro z hz
  choose d fd q m using fun i => hs i z hz
  refine ⟨⋃ i, d i, Set.finite_iUnion fd, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hk
    exact q i k hi
  · intro t D h s hs
    obtain ⟨i, hi⟩ := hc t D h
    obtain ⟨k,hk,h⟩ := m i t D hi s hs
    exact ⟨k,Set.mem_iUnion.mpr ⟨i,hk⟩,h⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current
