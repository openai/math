module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Slide
public import OAI.NumberTheory.Langlands.DG.Slice

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program cpx

/-!
Left multiplication on complexes and columns.
-/

variable {x p q : e.Packet}

lemma whisk_zero (a : Compatible x p) (b : Compatible x q) :
    whisk a b 0 = 0 :=
  map_zero (whiskAdd a b)

lemma whisk_sum {J : Type*} [Fintype J] (a : Compatible x p) (b : Compatible x q)
    (f : J → (p ⟶ q)) :
    whisk a b (∑ i, f i) = ∑ i, whisk a b (f i) :=
  map_sum (whiskAdd a b) f _

variable {X : (cpx e.Packet).Obj} (d : ∀ i, Compatible x (X.cell i))

@[instance_reducible]
def twirl : (cpx e.Packet).Obj :=
  cpx.mk X.idx (fun i => pair (d i)) X.shift
    (fun i j => whisk (d i) (d j) (X.d i j))
    (fun i j w => by rw [X.d_zero _ _ w, whisk_zero])
    (fun i j => by
      simp only [← whisk_comp]
      rw [← whisk_sum,X.d_sq,whisk_zero])

lemma twirl_sum (a : Compatible x p) (f : ∀ i, p ⟶ X.cell i) (j) :
    ∑ i : X.idx, whisk a (d i) (f i) ≫ (twirl d).d i j =
      whisk a (d j) (∑ i, f i ≫ X.d i j) := by
  rw [whisk_sum]
  exact Finset.sum_congr rfl fun i _ => (whisk_comp a (d i) (d j) _ _).symm

variable (a : Compatible x p) {n : ℤ} {f : ∀ i, p ⟶ X.cell i}

lemma twirl_cycle (h : Cycle X n p f) :
    Cycle (twirl d) n (pair a) (fun i => whisk a (d i) (f i)) where
  zero i w := by rw [h.zero i w, whisk_zero]
  sum j := (twirl_sum d a f j).trans (by rw [h.sum j, whisk_zero])

lemma twirl_boundary (b : Compatible x q) (g : q ⟶ p)
    (h : Boundary X n q (fun i => g ≫ f i)) :
    Boundary (twirl d) n (pair b) (fun i => whisk b a g ≫ whisk a (d i) (f i)) := by
  obtain ⟨z,t,w⟩ := h
  refine ⟨fun i => whisk b (d i) (z i), fun i s => ?_, fun j => ?_⟩
  · dsimp only
    rw [t i s, whisk_zero]
  · exact (twirl_sum d b z j).trans (by rw [w,whisk_comp _ a])

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
