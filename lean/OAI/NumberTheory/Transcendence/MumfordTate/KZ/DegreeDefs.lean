module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.UnitsDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations

/-!
# Degree of a period (Paper 1 prop:A-degree)

Over qbar, use the inverse comparison torsor for a geometric system
X. A regular function on this torsor over qbar may be given by a
polynomial p in matrix and inverse matrix entries, with coefficients
in qbar; it represents a number z if its value at P⁻¹ is z.

The proposition concerns a KZ integral in d variables (here strengthened
to a qbar-linear combination in ≤ d variables). If the function
represents this integral, it has degree ≤ d along any two-sided
translate of any conjugate of the Hodge cocharacter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology


open Groups Matrix

namespace Degree

/-- Span of KZ integrals up to a given number of variables. -/
def integralSpan (d : ℕ) : Submodule qbar ℂ :=
  Submodule.span qbar (Complex.ofReal '' {z | ∃ n ≤ d, IsRealPeriodIn n z})

abbrev HPred := RSys.Pred qbar HT

abbrev Poly (n : Type) := MvPolynomial (Bool × n × n) qbar

variable {n : Type} [DecidableEq n] [Fintype n] (X : HSys n)

/-- Evaluation at a torsor point (g · P⁻¹). -/
def read (g : GL n ℂ) : Poly n →ₐ[qbar] ℂ :=
  MvPolynomial.aeval (glEntries (g * X.P⁻¹))

/-- The σ-conjugate of the Hodge cocharacter from the Deligne splitting. -/
def nu (σ : GalC) (t : ℂˣ) : GL n ℂ :=
  twist σ (X.T (twist σ.symm t, 1))

def HasDegree (f : ℂˣ → ℂ) (d : ℕ) : Prop :=
  ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ ∀ t : ℂˣ, q.eval (t : ℂ) = f t

/-- Degree bound on all translates of all conjugates. This also includes
changing the Hodge cocharacter within its conjugacy class in MT (absorb
the extra conjugation by changing g and h). -/
def Bound (d : ℕ) (p : Poly n) : Prop :=
  ∀ g ∈ X.mt id, ∀ h ∈ X.mt id, ∀ σ,
    HasDegree (fun t => read X (g * nu X σ t * h) p) d

/-- Paper 1 prop:A-degree (see separately `UnitsResult`). -/
structure Result (geo : HPred) : Prop where
  /-- Evaluation faithful on functions. -/
  generic {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} (hX : geo X)
    (p q : Poly n) (eq : read X 1 p = read X 1 q) :
    ∀ g ∈ X.mt id, read X g p = read X g q
  /-- Every period has a torsor and function representing it. -/
  represented (z : ℂ) (hz : z ∈ periodRing) :
    ∃ (n : FI) (X : HSys n) (_ : geo X) (p : Poly n), read X 1 p = z
  /-- Degree bound (on any such torsor). -/
  bound {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} (hX : geo X)
    (p : Poly n) (d : ℕ) (hp : read X 1 p ∈ integralSpan d) :
    Bound X d p

end Degree

end OAI.NumberTheory.Transcendence.KZ
