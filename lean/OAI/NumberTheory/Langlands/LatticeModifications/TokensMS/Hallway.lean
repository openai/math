module

public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look

/-!
# W2: the book
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Dust Couture
open scoped Ac

namespace TokensMS

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {W : WireSys B.N}

variable {h : Hallway M g} {m : (B.script S W).Record}

theorem base {z : Look M W} (r : g.Ready) (k : h.Keyed z) (a : m.Sound) :
    PartialRecipe (h.year z) m ((h.actor z).weave m) :=
  partialRecipe r.on k.key.shiny.toReady _ a

variable [Reamp.{0}]

/-- At rank viewers, even after realizing, the signed
recipe is a strict kernel. -/
theorem top {d : RankDress W.op M} (r : g.Ready) (k : h.Keyed (h.look d)) (a : m.Sound) :
    Recipe (h.year (h.look d)) m ((h.actor (h.look d)).weave m) := by
  let x := (h.look d).y
  let g' := (h.actor (h.look d)).chart m
  refine ⟨base r k a, ?_⟩
  intro c hc X j z
  exact shine (x.a.port ()) g' W.op d.direct.base (g.raw W m)
    (fun A s => k.key.ker () m A a s)
    (k.key.shiny.valid m a).quotient c hc (k.key.mark () m c a hc) j z

end TokensMS

end OAI.NumberTheory.Langlands.LatticeModifications
