module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Thins.Attain
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Vanishing of inertia
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World

variable {k : Type} [Field k] {C : Canvas k} [GalCompact C.K] [Stabilizers C.K]
  [PrimeDistribution C.K]

open _root_.Filter

theorem thins (w : C.World) : C.Thins := by
  intro U hU
  obtain ⟨q, hq⟩ := LieQuotient.exists_kernel_subset hU
  have e := FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually
    (eventually_goodPrime_ker q.proj)
  let S : Cof := ⟨{p | goodPrime C.K (FinPlace.ratEquiv.symm p) {x | q.proj x = 1}}, e⟩
  have h := (w.subsets S.val {x | q.proj x = 1}).mpr (fun _ hp => hp)
  have le := (C.D.circles.inertia_le S.val q.kernel q.isClosed_kernel).mpr
    (fun x hx => (q.proj_eq_one x).mp (h hx))
  exact ⟨S, fun _ hx => hq (le ((C.D.circles.proj_eq_one ..).mp hx))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World
