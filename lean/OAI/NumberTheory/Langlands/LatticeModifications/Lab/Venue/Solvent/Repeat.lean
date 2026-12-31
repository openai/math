module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.Pull
public import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow

/-!
# Reindexed fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

variable {J : Type} {U' : UFrame J}

namespace Solvent

variable (hx : Solvent U V x) (f : U'.Reindex U)
include hx

lemma reindex : Solvent U' (V ∘ f) (fun j => x (f j)) where
  crew :=
    { ci := @UFrame.Reindex.ci _ _ _ _ f hx.crew.ci
      finite := hx.crew.finite
      bound := ⟨_, f.tendsto.eventually hx.crew.bench⟩ }
  purse :=
    { eventually := f.tendsto.eventually hx.purse.eventually
      bound := hx.purse.bound.imp fun _ => f.tendsto.eventually }

variable [BookLaw] [Price.InitialAPI]

lemma pull_reindex :
    ((Catalog.family U V).bup.send (Catalog.family U' (V ∘ f)).bup f
      (fun j => 𝟙 (V (f j)).C)).pull (pool U' (V ∘ f) (fun j => x (f j))) = pool U V x := by
  refine hx.via (hx.reindex f) f.tendsto
    (g := fun j => 𝟙 (V (f j)).C) ?_ ?_
  · have hz := L.tube_subset_ctube L.base_mem
    exact (Catalog.send_reindex (Catalog.family U V) f L.base).via
      hx.crew.stock.inPrint (hx.reindex f).crew.stock.inPrint hz L.base_mem (Catalog.band_reindex _ _)
  · exact (f.tendsto.eventually hx.purse.eventually).mono fun j h => h.pull_id

end Solvent
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
