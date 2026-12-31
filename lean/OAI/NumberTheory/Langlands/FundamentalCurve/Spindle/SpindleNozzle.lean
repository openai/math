module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Installations on a wire

Variation output: near-full core cuts on neutral wires.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections
open Filter Topology

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
variable [Serre.Available.{0}]
variable {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G))

/-- Near-full core probe. Validity separately. -/
structure Nozzle (X : Clear U R) where
  c : I → ℝ
  k (i : I) : D.sub.sys.pred (X.rep i)

namespace Nozzle

/-- Spectator installation. -/
def idle (X : Clear U R) : Nozzle D X where
  c _ := 0
  k _ := ⊤

variable {D} {X Y : Clear U R} (a : Nozzle D X)

def cut (i : I) : Sb ((amber U R X).rep i) :=
  D.sub.incl (a.k i)

def move (z : I → TimeGroup G) : Nozzle D X where
  c i := (z i).scale * a.c i
  k i := D.action.act (z i) (a.k i)

def tensor (b : Nozzle D Y) : Nozzle D (X ⊗ₒ Y) where
  c i := a.c i + b.c i
  k i := D.sub.sys.ten.rect (a.k i) (b.k i)

/-- For common shift. -/
def plus (b : Nozzle D Y) : Nozzle D (bip X Y) where
  c := a.c
  k i := D.sub.sys.prod (a.k i) (b.k i)

def score (i : I) (s : Sb ((amber U R X).rep i)) : EReal :=
  (R.ofN (X.rep i)).d s + ((a.c i * R.rank s.obj : ℝ) : EReal)

/-- Trimmed. Last two lines give tail control (call/put). -/
structure Valid : Prop where
  finite (i : I) : (R.ofN (X.rep i)).d (a.cut i) ≠ ⊥
  full : (rawPlan U R).sub (amber U R X) a.cut = ⊤
  upper (ε : ℝ) : 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
    ∀ s, s ≤ a.cut i → a.score i s ≤ (t * R.rank s.obj + ε : ℝ)
  lower (ε : ℝ) : 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
    ∀ s, s ≤ a.cut i →
      a.score i s ≤ a.score i (a.cut i) + ((t * (R.rank (a.cut i).obj - R.rank s.obj) + ε : ℝ) : EReal)

/-- Relaxed degree on all cuts in the raw category. -/
def d (K : Sb (amber U R X)) : EReal :=
  ⨆ (s : ∀ i, Sb ((amber U R X).rep i)) (_ : ∀ i, s i ≤ a.cut i) (_ : (rawPlan U R).sub (amber U R X) s = K),
    limsup (fun i => a.score i (s i)) U.f

def DegreeOK : Prop := ∃ E : Degree (Sb (amber U R X)), ∀ K, E K = a.d K

open scoped Classical in
def degree : Degree (Sb (amber U R X)) :=
  if h : a.DegreeOK then Classical.choose h else 0

theorem degree_apply (h : a.DegreeOK) (K : Sb (amber U R X)) : a.degree K = a.d K := by
  rw [degree, dite_eq_left h]
  exact Classical.choose_spec h K

end Nozzle

/-- Valid nozzles give degrees, with recovery. -/
class NozzleAPI : Prop where
  good {I : Type} {U : UFrame I} [U.CI] {R : Arith} [R.NeutralTensor]
    [Serre.Available.{0}]
    {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
    {X : Clear U R} (a : Nozzle D X) :
    a.Valid → a.DegreeOK ∧
      Tendsto (fun i => a.score i (a.cut i)) U.f (𝓝 (a.d ⊤)) ∧
      ∀ K : Sb (amber U R X), ∃ s, (∀ i, s i ≤ a.cut i) ∧
        (rawPlan U R).sub (amber U R X) s = K ∧
        Tendsto (fun i => a.score i (s i)) U.f (𝓝 (a.d K))

variable {D}

theorem Nozzle.Valid.degreeOK [NozzleAPI] [U.CI] {X : Clear U R}
    {a : Nozzle D X} (h : a.Valid) : a.DegreeOK :=
  (NozzleAPI.good a h).1

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
