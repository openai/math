module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux
public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Strict
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam

open Pair.Illum
open Emission Supply PIT
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

open Touchdown

section

variable {I σ : Type} {dim : σ → ℕ}

/-- Last packet budgets. -/
def Cheap {M : Machine I} {U : UFrame I} (d : Deck U)
    (q : Emission.Reel M (Probe.Line ℚ dim)) : Prop :=
  ∀ x, Last d (q.packet x).use

/-- Bare credentials for reprinting. -/
structure Lower {K : Ac.{0}} [Tensor K] {T : Theme I}
    (P : Bonus.Port K T) (p : P.x.Buttons) (s : ℕ → ℕ)
    (d : Deck P.U) (r : Rule P dim) : Prop where
  cheap : Cheap d r.reel
  bound : Bound P (Last d) p s r
  free : Cabled P p s r

end

abbrev port (f : Starlight) {I : Type} (U : UFrame I) (F : Face) (m : f.records I) :
    Bonus.Port f.K (f.S.theme I) :=
  ⟨f.years I, U, F, m⟩

/-- Applies even to the prism's ruler (when the fee is zero). Bare and
paid raw batches coincide, hence the budget applies to both readings. -/
structure Both {I : Type} [Serre.Available.{0}] {f : Starlight}
    {U : UFrame I} {F m c} {t : XP.Narrow (f.years I)} {a n x b v}
    (p : (f.years I).Buttons) (s : ℕ → ℕ)
    (d : Deck U) (g : Duet f U F m c t a n x b v) : Prop where
  bare : Lower (port f U F m) p s d g.bare.ruler
  prism (h : b = 0) : Lower (port f U F m) p s d (g.prism h).ruler

open XP

structure Result : Prop where
  wheel {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}
      {x : Years K T} {p : ∀ i, Lamp (x i).bench} {t : Torches x p}
      [Serre.Available.{0}] {σ : Type} [Finite σ] {F a m b s d} :
    t.Funds U F a m b s d → ∀ {f : σ → Fee}, (∀ i, (f i).Live F a) →
      ∃ z : t.Wheel F m s f, t.Paid U F a f z ∧ Last d z.atlas.whole
  track {I : Type} [Serre.Available.{0}] {f : Starlight}
      {U : UFrame I} {F m p s d x v} :
    (f.years I).Age U p s d F m → F.supports x → F.White v → ∀ c,
      ∃ z : Track (f.bare U F m c) (F.light s) x 0 v 0,
        Lower (port f U F m) p s d z.ruler
  paid {I : Type} [Serre.Available.{0}] {f : Starlight}
      {U : UFrame I} {t : XP.Narrow (f.years I)} {F a m p s d x v w} :
    t.Funds U F a m p s d → F.supports x → Live F a v w → ∀ b c,
      ∃ z : Track (f.paid U F m c t a) (F.light s) x b v w,
        Cheap d z.ruler.reel
  duet {I : Type} [Serre.Available.{0}] {f : Starlight}
      {U : UFrame I} {t : XP.Narrow (f.years I)} {F a m p s d x v} :
    t.Funds U F a m p s d → F.supports x → F.White v → ∀ b c,
      ∃ z : Duet f U F m c t a (F.light s) x b v, Both p s d z

end OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam
