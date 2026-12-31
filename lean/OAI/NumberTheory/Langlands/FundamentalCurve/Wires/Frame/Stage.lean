module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Replay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.State

/-!
# Compression at a stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}

namespace Wires.Frame

/-- A replay of the whole state to a new state. -/
structure Carries (B : Stage m) (a : M) (F : W.Frame (m a)) (p : B.Rows)
    (u z : P.Word) (c : Corner u.obj z.obj) (S T : B.State) (f : S.R →ₐ[k] T.R) : Prop where
  replays : Replays Subtype.val (m a) F.put (B.rowMove p) u z c
    (fun x => S.values x a) (fun x => T.values (f x) a)
  support {x s} : x ∈ S.word s → f x ∈ T.word (z.rows ∪ (s.map p.emb \ u.rows))
  disjoint {x s} : x ∈ S.word s → Disjoint (s.map p.emb) u.rows →
    T.values (f x) = moveFamily m (B.rowMove p) (S.values x) ∧ f x ∈ T.word (s.map p.emb)

/-- Stage replay principle. -/
def CanCarry (B : Stage m) (a : M) (F : W.Frame (m a)) : Prop :=
  ∀ (S : B.State) (p : B.Rows)
    (u z : P.Word) (c : Corner u.obj z.obj),
    c.Valid (fun _ _ => W.score.Strict) →
    Disjoint u.rows z.rows → (∀ i, p i ∉ z.rows) →
    (∀ i ∈ z.rows, ∀ n s x, ¬ (B.color i).seed i n s x) →
    Respects (F.put u c.e) (fun x => (m a).move (B.rowMove p) (S.values x a)) →
    ∃ (T : B.State) (f : S.R →ₐ[k] T.R), F.Carries B a p u z c S T f
