module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Translator
public import OAI.NumberTheory.RankCircuits.DeskTheory.Watch
public import OAI.NumberTheory.RankCircuits.DeskTheory.Grading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

/-- Worlds for a Kit from the sessions pricing its lab. -/
structure Estate (k : Kit C) where
  arena (v : FinPlace K) : Arena C v.2
  lab (v : FinPlace K) : k.lab (some v) = hotLab (arena v)
  see {α : Type} (d : Desk k.setup α) (v : FinPlace K) :
    (st d).reel.Watches (arena v) (d.world v)

theorem exists_estate (A : Arenas C) : ∃ k : Kit C, Nonempty (Estate k) := by
  let arena (v : FinPlace K) : Arena C v.2 := A v.1 v.2
  let k : Kit C :=
    { lab := fun
        | none => simpleLab C .cold
        | some v => hotLab (arena v)
      world := fun d v => d.ready.world (arena v) }
  exact ⟨k, ⟨⟨arena, fun _ => rfl, fun d v => (st d).ready.watches (arena v)⟩⟩⟩

namespace Estate

variable (E : Estate k)
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

lemma watch (hx : x.Ready) (v : FinPlace K) :
    x.Watches (E.arena v) ((k.desk hx).world v) :=
  E.see (k.desk hx) v

include E

lemma traffic : k.Traffic where
  inlet hx hy _ h v := (E.watch hx v).inlet (E.watch hy v) h
  residual hx f :=
    ⟨fun v => (E.watch hx v).attach (E.watch (hx.residual f) v),
      fun v => (E.watch (hx.residual f) v).vanish_residual⟩
  flight hx _ hf _ hT v :=
    (E.watch hx v).flight (hx.flight hf hT).toStock (E.watch _ v)

theorem grading : Grading k.setup := E.traffic.grading

lemma forward (d : Desk k.setup α) (v : FinPlace K) : (d.world v).Forward :=
  have := (st d).ready.toStock.finite
  (E.see d v).forward (st d).ready.behind (Eventually.of_forall fun _ =>
    ⟨0,(add_zero _).symm⟩)

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
