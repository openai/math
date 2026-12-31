module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Still

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Reserve a bank for horizontal flights
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Cube

variable {I : Type} {M : Machine I}

lemma clearance (U : UFrame I) (v : Viewer M) : Clearance U v := by
  classical
  intro n φ
  let J := { ij : Vtx n × Vtx n // ij.1 ≤ ij.2 }
  choose a t g using fun j : J => (φ.path j.2).tiny (U := U)
  let b : Region M := fun i => Finset.univ.sup fun j => a j i
  refine ⟨fun i => (b i)ᶜ, .of_forall fun i => ?_, ?_⟩
  · have h : (M.bench i).S.Tiny (b i) :=
      Finset.sup_induction (M.bench i).S.tiny_bot
        (fun _ e _ => (M.bench i).S.tiny_sup e) (fun j _ => t j i)
    simpa using (M.bench i).S.bank_top.sdiff h
  intro _ _ f u i j e
  have k : (φ.path e.le).Uses U b :=
    (g ⟨(i,j),e.le⟩).mono (.of_forall fun i => Finset.le_sup (f := fun j => a j i) (Finset.mem_univ _))
  have kk : ((φ.path e.le).tape v.mask).Uses U b := Filter.Eventually.mono k (fun i h => h _)
  exact (u.interchange kk (.of_forall fun _ => disjoint_compl_left)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
