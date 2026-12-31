module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Reads

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program cpx

/-!
Effaceability of the reading gives challenge solution and successor
exactness.
-/

namespace Cue

variable {X : (cpx e.Packet).Obj} {s : Word e} {f : ∀ i, s.pkt ⟶ X.cell i}
  {x : Context M D} {r : Reader M D} {d : e.Packet → Prop}

lemma solve (p : r.Proper e x d) (ds : d s.pkt) (h : Cycle X 0 s.pkt f)
    (k : (Reader.page p).reads X 0) :
    (cue X s f).Solved r x ∧ (follow X s f).Exact r x := by
  obtain ⟨D,a⟩ := k
  let Y := (Reader.page p).apply X D
  have en (n) : Enumerates Y n (cell X n) :=
    let w := enumeration X n
    ⟨w.inj,w.shift,w.all⟩
  let v (i) : (s.pkt ⟶ X.cell i) →+ (r.see e x s.pkt ⟶ Y.cell i) :=
    .mk' (r.view e x) (fun _ _ => p.add _ _ ds (D i))
  have c : Cycle Y 0 _ (fun i => v i (f i)) := by
    constructor
    · intro i w
      rw [h.zero i w, map_zero]
    · intro j
      rw [← map_zero (v j), ← h.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => (p.comp (f i) (X.d i j) ds (D i) (D j)).symm

  have focus : Focus Y 0 (fun i => v i (f i)) := c.zero
  have e₁ := (focus.efface_block (en 1) (en 0)).mp (eff_iff.mp a _ _ c)
  have e₂ := (eff_iff_block (u := cell X (-1)) (en 1) (en 0)
    (by rw [zero_sub]; exact en _)).mp a
  exact ⟨e₁,e₂⟩

end Cue

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
