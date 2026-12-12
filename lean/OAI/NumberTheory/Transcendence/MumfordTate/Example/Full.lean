module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.FullDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ComparisonTheorem
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
import OAI.NumberTheory.Transcendence.Groups.Spectrum

/-!
# Extension in the full category

Upgrade both examples to explicit compatibility with the full
geometric systems. In the logarithm case this follows immediately
from G, since our archimedean system morphology uses maps rational
on both sides. In the √2 case, equality with the full category
group follows from G identifying a single monodromy closure.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example
open Groups Deep

variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma fullShape_of (g : G.ComparisonTheorem) (X : Sys ⊥ (Option ι))
    (hX : Geometric comparisonPP ⊥ X) (e : ExtensionShape (X.restrict qbar RI.hod)) :
    FullShape X := by
  have c := g.closed.tens ⊥
  have hc := c.sum g.tate hX
  have hd := c.sum hX (show Geometric comparisonPP ⊥ (trivialSystem ι) from c.trivialSys _)
  have i : tateSys.IsHom X (inc ι) := by
    refine ((g.conclusions _ hc).results.generic.isHom_iff _).mpr ⟨e.mono.rat, ?_⟩
    rw [show tateSys.dR X (inc ι) = _ from e.mono_dR, isRationalPoint_bot]
    exact e.mono.rat
  have p : X.IsHom (trivialSystem ι) (proj ι) := by
    refine ((g.conclusions _ hd).results.generic.isHom_iff _).mpr ⟨e.epi.rat, ?_⟩
    rw [show X.dR (trivialSystem ι) (proj ι) = _ from e.epi_dR, isRationalPoint_bot]
    exact e.epi.rat
  refine ⟨e, hX, i, p, ?_⟩
  intro ℓ σ
  rw [RSys.sum_rho, charpoly_glSum]
  exact charpoly_exact (i.comm (.et ℓ σ)) (p.comm (.et ℓ σ)) e.mono_inj e.epi_surj e.exact_seq

theorem LogFull.assemblyStep (g : G.ComparisonTheorem) (h : LogExample) :
    LogFull := by
  intro r he
  apply fullShape_of g
  · exact (g.closed.tens ⊥).dual (g.applicability.cell LandsIn.rat r).geometric
  · change ExtensionShape r.hsys.dual
    rw [he]
    exact h.extension

theorem Square.GroupIdentification.assemblyStep (g : G.ComparisonTheorem) :
    Square.GroupIdentification := by
  intro k _ _ _ r d u G h
  let X := r.sys comparisonPP ⊥
  have hx : Geometric comparisonPP ⊥ X := (g.applicability.cell LandsIn.rat r).geometric
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply SetLike.coe_injective
  exact (h.closure p).symm.trans
    ((g.conclusions _ hx).results.components.monodromy_closure p)

end OAI.NumberTheory.Transcendence.MumfordTate.Example
