module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pool.Word

/-!
# Replaying a pool operation under compression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open scoped Ac Classical

variable {C : Ac.{0}} [Tensor C] {k V : Type} [CommRing k] {P : Pool V} {d : Model k P}

/-- Evaluators on words. -/
abbrev Put (L : V → C) (d : Model k P) :=
  (w : P.Word) → Mor (w.ctx.eval L) (w.ctx.eval L) → d.R

/-- Replay a pool interpretation through a rectangular corner. Before compression,
move all inputs by a given row placement so the fresh rows used in the compression
are free. The source word can already include amplifier rows. -/
structure Replays (L : V → C) (d : Model k P) (put : Put L d)
    (p : P.Move) (u z : P.Word)
    (c : Corner (u.ctx.eval L) (z.ctx.eval L))
    {R : Type} (ρ ρ' : R → d.R) : Prop where
  fresh (i) : p i ∉ z.rows
  replay (x) (t : P.Word) (hu : Disjoint u.rows t.rows) (hz : Disjoint z.rows t.rows)
    (f) : d.move p (ρ x) = put (u.pair t hu) f →
      ρ' x = put (z.pair t hz) ((c.pad (t.ctx.eval L)).read f)
  support {x s} : ρ x ∈ d.onWord s →
    ρ' x ∈ d.onWord (z.rows ∪ (s.map p.emb \ u.rows))
  disjoint {x s} : ρ x ∈ d.onWord s →
    Disjoint (s.map p.emb) u.rows → ρ' x = d.move p (ρ x)

/-- A corner idempotent describes either a sub or a quotient. -/
def Respects {R S : Type} [Mul S] (e : S) (α : R → S) : Prop :=
  (∀ x, α x * e = e * α x * e) ∨ (∀ x, e * α x = e * α x * e)

variable (L : V → C) (d : Model k P)

/-- Replay principle for a coherently framed pool. -/
def CanReplay (put : Put L d) : Prop :=
  ∀ {R : Type} [Ring R] [Algebra k R] (ρ : R →ₐ[k] d.R)
    (p : P.Move) (u z : P.Word) (c : Corner (u.ctx.eval L) (z.ctx.eval L)),
    Disjoint u.rows z.rows → (∀ i, p i ∉ z.rows) →
    Respects (put u c.e) (fun x => d.move p (ρ x)) →
    ∃ ρ' : R →ₐ[k] d.R, Replays L d put p u z c ρ ρ'
