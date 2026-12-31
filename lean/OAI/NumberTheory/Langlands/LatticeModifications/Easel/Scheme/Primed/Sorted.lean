module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged

/-!
# Sorted rates for primed weaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


open Vacuum Dust Filter

lemma Scheme.Primed.sorted
    {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {c : ∀ i, Cost (N i)} {S : Scheme} {D : Deck U} {r w vol t}
    (h : S.Primed D t r c w vol) :
    ∀ᶠ i in U.f, (r i).Sorted (D.tray i) := by
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := h.traces
  apply D.epoch.eventually_iff.mpr
  filter_upwards [e,h.choir.valid.sync] with i k s
  have p : (D.tray i).Prices (D.epoch.inn i) r :=
    fun _ a _ b => k.1.core.speed a b
  filter_upwards [p.sorted,s] with _ p s using p.sync s

end OAI.NumberTheory.Langlands.LatticeModifications.Easel
