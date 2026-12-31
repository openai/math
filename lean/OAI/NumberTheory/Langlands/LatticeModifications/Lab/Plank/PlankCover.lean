module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank

/-!
# Cover interior by full planks
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank

variable {ι : Type} [Finite ι] {L : Lab ι}

theorem exists_cover {y} (hy : L.Pos y) :
    ∃ p : Plank ι, p.Full ∧ p.All (fun x => L.Pos (qr x)) ∧ p.cone.Pos y := by
  obtain ⟨p,hp,ha⟩ := exists_full L
  have sub : Continuous (y - ·) := continuous_const.sub continuous_id
  obtain ⟨u,hu,pu⟩ := mem_closure_iff.mp p.cone.nn_zero _ (L.isOpen.preimage sub)
    (show L.Pos (y - 0) by simpa)
  obtain ⟨x,hx,px⟩ := dense_qr.exists_mem_open
    (L.isOpen.inter (p.cone.isOpen.preimage sub))
    ⟨y-u,hu,(show p.cone.Pos (y - (y-u)) by rw [sub_sub_cancel]; exact pu)⟩
  let q := p ⊔ ofFamily (fun _ : Unit => x)
  have le : p ≤ q := le_sup_left
  have hq := hp.mono le
  refine ⟨q,hq,ha.sup (all_family (fun _ => hx)),?_⟩
  have pq := hp.pos_le_of_le le (y - qr x) px
  have hxq : x ∈ q := mem_sup.mpr (.inr (mem_ofFamily.mpr ⟨(),rfl⟩))
  simpa using pq.add_nn (hq.nn hxq)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank
