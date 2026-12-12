module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTests
public import OAI.RingTheory.JetDerivatives

/-!
# Jet data for filtered rank tests

The rank tests use jet targets together with polynomial graph identities,
regularity conditions, and agreement between the target jets and their lifts.
-/

@[expose] public noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PolyAction

namespace FilteredTestSystem

variable (r : FilteredTestSystem)

local notation "D" => (Fin r.n ⊕ Fin r.n)

/-- Data entering the model-frame rank estimates. Jet order `i` is inclusive,
typically `R−1` on entry; truncate further for individual ranks. -/
structure JetRankData (F : Type*) [CommRing F] (i : ℕ) where
  X : D → Jet D i F
  T : Jet Unit i F
  G : Fin r.w → Jet D i F
  m : Jet Unit i F
  N : r.Mons → Jet Unit i F
  q : Fin r.w × r.Mons → Jet Unit i F

namespace JetRankData

variable {r} {F : Type*} {i : ℕ}

section
variable [CommRing F] (s : r.JetRankData F i)

/-- Desired operations, one per input per output.
Polynomial slots give Hasse coefficients (up to a scale).
-/
def plan : Bool → r.shape.In → Jet (ThetaLimit r.n) i F
  | false, .inl (.x β) => Jet.rename ThetaLimit.x (monoEval β.val s.X)
  | false, .inl (.i p) => Jet.rename ThetaLimit.x (s.G p.1 * monoEval p.2.val s.X)
  | false, .inl (.t j) => Jet.rename (fun _ => ThetaLimit.t) (s.T ^ j.val)
  | true, .inl (.v j) => Jet.rename (fun _ => ThetaLimit.t) (s.T ^ j.val)
  | false, .inl (.b j) => Jet.rename (fun _ => ThetaLimit.t) (s.m * s.T ^ j.val)
  | true, .inl (.b j) => Jet.rename (fun _ => ThetaLimit.t) (-(s.T ^ j.val))
  | false, .inl (.g β) => Jet.rename (fun _ => ThetaLimit.t) (s.N β)
  | true, .inl (.q p) => Jet.rename (fun _ => ThetaLimit.t) (s.q p)
  | false, .inr β =>
    Jet.rename ThetaLimit.x (monoEval β.val (fun j => -(s.X (.inr (r.sel j)) - 1)))
  | false, .inl (.v _)
  | false, .inl (.q _)
  | true, .inl (.x _)
  | true, .inl (.i _)
  | true, .inl (.t _)
  | true, .inl (.g _)
  | true, .inr _ => 0

/-- ArithmeticArcs identity at the selected coordinates, and interpretation
of extras as restriction and divided restriction. -/
structure Graph (τ : F) (ℓ : ThetaLimit r.n → F)
    (W : D → Jet Unit i F) : Prop where
  vanish (c) : Jet.constant (W c) = 0
  arc (j : Fin r.h) :
    τ • (W (.inl (r.sel j)) + algebraMap F _ (ℓ (.x (.inl (r.sel j))))) =
      Jet.subst W vanish (s.X (.inr (r.sel j)) - 1)
  restrict (β) :
    s.N β = Jet.subst W vanish (monoEval β.val s.X)
  div (p) :
    s.m * s.q p = Jet.subst W vanish (s.G p.1 * monoEval p.2.val s.X)

end

/-- Regular exponential coordinates and high gradient rank at center.
Scale nonzero will be a separate assumption. -/
structure Regular [Field F] [Algebra ℚ F] (s : r.JetRankData F i)
    (τ : F) (x : D → F) (t : F) : Prop where
  X (c) : s.X c = Jet.expCoordinate i τ x c
  T : s.T = Jet.expCoordinate i τ (fun _ => t) ()
  x_ne (c) : x c ≠ 0
  t_ne : t ≠ 0
  narrow : Jet.HasTangentCorankBound (r.h - 1) s.G

/-- Agreement of lifts with targets through required orders. -/
def LiftAgreement [Field F] (s : r.JetRankData F (r.R - 1))
    (τ : F) (A : Jet (ThetaLimit r.n) (r.R - 1) F) (h : r.shape.Lifts F) : Prop :=
  ∀ (o : Bool) (k : r.shape.In) (d : ThetaLimit r.n →₀ ℕ), d.degree < r.shape.level k →
    (h o k).coeff d =
      Jet.coeff d ((τ⁻¹ ^ r.shape.level k) • (A * s.plan o k))

/-! ### Truncation -/

section
variable [CommRing F] {i' : ℕ} (s : r.JetRankData F i) (hi : i' ≤ i)

def trunc : r.JetRankData F i' where
  X c := Jet.trunc hi (s.X c)
  T := Jet.trunc hi s.T
  G j := Jet.trunc hi (s.G j)
  m := Jet.trunc hi s.m
  N j := Jet.trunc hi (s.N j)
  q p := Jet.trunc hi (s.q p)

theorem trunc_plan (o k) :
    Jet.trunc hi (s.plan o k) = (s.trunc hi).plan o k := by
  rcases k with (_|_|_|_|_|_|_) | β <;> cases o <;>
    simp [plan, Jet.trunc_rename, map_monoEval, trunc]

theorem Graph.trunc {s : r.JetRankData F i} {τ ℓ W}
    (h : s.Graph τ ℓ W) :
    (s.trunc hi).Graph τ ℓ (fun c => Jet.trunc hi (W c)) where
  vanish c := by simp [h.vanish]
  arc j := by
    simpa [Jet.trunc_subst, JetRankData.trunc] using congrArg (Jet.trunc hi) (h.arc j)
  restrict β := by
    simpa [Jet.trunc_subst, JetRankData.trunc, map_monoEval] using
      congrArg (Jet.trunc hi) (h.restrict β)
  div p := by
    simpa [Jet.trunc_subst, JetRankData.trunc, map_monoEval] using
      congrArg (Jet.trunc hi) (h.div p)

end

theorem Regular.trunc [Field F] [Algebra ℚ F] {s : r.JetRankData F i} {τ x t}
    (h : s.Regular τ x t) {i'} (hi : i' ≤ i) :
    (s.trunc hi).Regular τ x t where
  X c := by simp [JetRankData.trunc, h.X]
  T := by simp [JetRankData.trunc, h.T]
  x_ne := h.x_ne
  t_ne := h.t_ne
  narrow := h.narrow.trunc hi

end JetRankData
end FilteredTestSystem

end OAI.NumberTheory.Transcendence.PadicSchanuel
