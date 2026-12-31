module

public import OAI.NumberTheory.Langlands.WireSys.Cooling
public import OAI.NumberTheory.Langlands.WireSys.Quoted.Align
public import OAI.NumberTheory.Langlands.WireSys.Resolution

/-!
# Abstract continuation

This is the effective case of cocycle continuation at the level of
tariffs on abstract wire systems. It is here that the main P2 ideas
of face-to-face mixed connectors, recurrence, solving at negative infinity
and lifting of optimizers are required. We follow these ideas with
simplifications.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
open Multiplicative

universe v

section
variable {C : Ac} [Tensor C] {M S : WireSys C}

structure Quoted.Stage (P : M.Quoted)
    (a : S.RightAct (Multiplicative ℝ)) (i : S.Emb M) : Prop where
  cool : P.CanCool
  cont : a.IsContinuous
  sync {Y : C} (x : S.pred Y) (t : ℝ) :
    P.Sync i (i.comp (a.act (ofAdd t))) t x

end

/-- A flow on a wire system can be continued to a root for the splitting problem,
and the root can be situated in the same ambient with good tariff behavior. -/
def Continuation : Prop :=
  ∀ {C : Ac.{v}} [Tensor C] {M S : WireSys C}
    [M.Independent] [M.Attained] [S.Independent] [S.Attained]
    {P : M.Quoted} {a : S.RightAct (Multiplicative ℝ)} {i : S.Emb M},
    P.Stage a i →
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MeasurableSpace G] [BorelSpace G] {X : C} {p : S.Label (X ⊗ₒ X) G},
      S.Effective X p →
      ∃ (T : WireSys C) (_ : T.Independent) (_ : T.Attained) (f : S.Emb T) (j : T.Emb M)
        (R : Resolution a f X G),
        j.comp f = i ∧ T.Splits X (f.label p) R.u ∧
        ∀ (z : TimeGroup G) {Y : C} (x : T.pred Y), P.Sync j (j.comp (R.d.act z)) z.1.toAdd x

end OAI.NumberTheory.Langlands.WireSys
