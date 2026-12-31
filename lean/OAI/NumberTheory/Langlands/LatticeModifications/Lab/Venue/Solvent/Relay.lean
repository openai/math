module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Rowwise pullback
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

namespace Solvent

open Topology

variable {W : I → Venue L}

lemma pull {g : ∀ i, (W i).C ⟶ (V i).C} (h : Solvent U V x) (hw : Crew U W)
    {r : I → ℝ} {d} (hr : Tendsto r U.f (𝓝 d))
    (hq : ∀ᶠ i in U.f, (W i).P.Quotes (V i).P (g i).h.obj L.base L.base (r i)) :
    Solvent U W (fun i => (g i).pull (x i)) where
  crew := hw
  purse :=
    { eventually := h.purse.eventually.mono fun _ c => c.pull _
      bound := by
        obtain ⟨k, f⟩ := h.purse.bound
        obtain ⟨t, ht⟩ := exists_gt (k * d)
        use t
        filter_upwards [f, hw.bench, hq, (hr.const_mul k).eventually
          (gt_mem_nhds ht)] with i a b q l
        exact (a.pull_quotes q).mono b (L.tube_subset_ctube L.base_mem) l.le }

end Solvent
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
