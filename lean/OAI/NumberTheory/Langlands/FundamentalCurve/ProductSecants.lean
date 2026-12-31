module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Secants (interface)

Embedding form and rank-convergence (intersection, the test in normal form).
`Multi` variant: collapse to a collection of axes; only require separation
within fibers.  Uniform versions separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Filter Topology WireSys

variable {B : Base} {I J K : Type} (T : Tower B)

/-- Pairwise escape of time differences. -/
def Escapes (z : I → J → T.Z) (l : Filter I) : Prop :=
  ∀ j j', j ≠ j' →
    Tendsto (fun i => |(z i j).1.toAdd - (z i j').1.toAdd|) l atTop

/-- Escape in the fibers of f. -/
def EscapesOn (f : J → K) (z : I → J → T.Z) (l : Filter I) : Prop :=
  ∀ j j', f j = f j' → j ≠ j' →
    Tendsto (fun i => |(z i j).1.toAdd - (z i j').1.toAdd|) l atTop

variable [B.R.NeutralTensor] [Finite J] [Finite K] {U : UFrame I} {S : WireSys B.R.N}

/-- Characterizes the secant embedding. -/
def IsSecant (z : I → J → T.Z) (Q : UL U (fun _ => T.unary) S)
    (e : (T.prod J).Emb S) : Prop :=
  ∀ (j : J) {X} (p : T.unary.pred X),
    e (T.axis j p) = Q.cls fun i => T.D.action.act (z i j) p

/-- Variant collapsing to multiple axes. -/
def IsMultiSecant (f : J → K) (z : I → J → T.Z)
    (Q : UL U (fun _ => T.prod K) S) (e : (T.prod J).Emb S) : Prop :=
  ∀ (j : J) {X} (p : T.unary.pred X),
    e (T.axis j p) = Q.cls fun i => T.axis (f j) (T.D.action.act (z i j) p)

class SecantLaws (T : Tower B) : Prop where
  existsUnique_secant {I J : Type} [Finite J] {U : UFrame I} {S : WireSys B.R.N}
    {z : I → J → T.Z} (h : T.Escapes z U.f) (Q : UL U (fun _ => T.unary) S) :
    ∃! e, T.IsSecant z Q e
  existsUnique_multiSecant {I J K : Type} [Finite J] [Finite K] {U : UFrame I}
    {S : WireSys B.R.N} {f : J → K} {z : I → J → T.Z}
    (h : T.EscapesOn f z U.f) (Q : UL U (fun _ => T.prod K) S) :
    ∃! e, T.IsMultiSecant f z Q e
  tendsto_rk {I J : Type} [Finite J] {l : Filter I} {z : I → J → T.Z}
    (h : T.Escapes z l) {X} (p : J → T.unary.pred X) (s : Finset J) :
    Tendsto (fun i => rk (s.inf fun j => T.D.action.act (z i j) (p j))) l
      (𝓝 (rk (s.inf fun j => T.axis j (p j))))

variable {T} [T.SecantLaws] {z : I → J → T.Z}

theorem Escapes.secant (h : T.Escapes z U.f) (Q : UL U (fun _ => T.unary) S) :
    ∃! e, T.IsSecant z Q e :=
  SecantLaws.existsUnique_secant h Q

theorem EscapesOn.secant {f : J → K} (h : T.EscapesOn f z U.f)
    (Q : UL U (fun _ => T.prod K) S) :
    ∃! e, T.IsMultiSecant f z Q e :=
  SecantLaws.existsUnique_multiSecant h Q

theorem Escapes.tendsto_rk {l : Filter I} (h : T.Escapes z l)
    {X} (p : J → T.unary.pred X) (s : Finset J) :
    Tendsto (fun i => rk (s.inf fun j => T.D.action.act (z i j) (p j))) l
      (𝓝 (rk (s.inf fun j => T.axis j (p j)))) :=
  SecantLaws.tendsto_rk h p s

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- The secants theorem. -/
class SecantAPI : Prop where
  laws {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.SecantLaws

attribute [instance] SecantAPI.laws

end OAI.NumberTheory.Langlands.FundamentalCurve
