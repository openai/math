module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Data.Finset.Lattice.Fold

/-! Finite joins as a converging net. -/

@[expose] public section

namespace OAI.Topology.Langlands

open Filter _root_.Topology

variable {L : Type*} [CompleteLattice L] [TopologicalSpace L]

lemma tendsto_finset_sup [SupConvergenceClass L] {ι : Type*} (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have e : (⨆ i, f i) = ⨆ s : Finset ι, s.sup f :=
    le_antisymm (iSup_le fun i => le_iSup_of_le {i} (by simp))
      (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup f i)
  rw [e]
  exact tendsto_atTop_iSup fun _ _ h => Finset.sup_mono h

lemma closed_iSup [SupConvergenceClass L] {p : L → Prop} (hp : IsClosed {x | p x})
    (hb : p ⊥) (hs : ∀ {x y}, p x → p y → p (x ⊔ y)) {ι : Sort*} {f : ι → L}
    (hf : ∀ i, p (f i)) : p (⨆ i, f i) := by
  have e : (⨆ i, f i) = ⨆ j : PLift ι, f j.down :=
    le_antisymm (iSup_le fun i => le_iSup_of_le (PLift.up i) le_rfl)
      (iSup_le fun _ => le_iSup f _)
  rw [e]
  exact hp.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun _ =>
    Finset.sup_induction hb (fun _ hx _ hy => hs hx hy) (fun _ _ => hf _))

lemma tendsto_finset_inf [InfConvergenceClass L] {ι : Type*} (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) f

lemma closed_iInf [InfConvergenceClass L] {p : L → Prop} (hp : IsClosed {x | p x})
    (ht : p ⊤) (hi : ∀ {x y}, p x → p y → p (x ⊓ y)) {ι : Sort*} {f : ι → L}
    (hf : ∀ i, p (f i)) : p (⨅ i, f i) :=
  closed_iSup (L := Lᵒᵈ) (p := p) (f := f) hp ht hi hf

end OAI.Topology.Langlands
