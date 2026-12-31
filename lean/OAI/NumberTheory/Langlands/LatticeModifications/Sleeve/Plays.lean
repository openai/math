module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Word
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Writing a stride
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac


open Payroll Cuisine
section
variable {B : Bench}

@[instance_reducible]
def worn (A : Tokens) (E P : B.N) :
    Posture ((checkword A E P).term ()) (deg A) (P ⊗ₒ E) :=
  ⟨rfl,tBraid _ _⟩

lemma writes {Y : Tokens} {P : B.N} (r : Graded B.N Grade)
    (f : Mor P (r.v (deg Y) ⊗ₒ P)) {A A' : Tokens}
    (h : CatWords A Y A') (E : B.N) :
    (worn A E P).Writes (worn A' E P) (h := deg Y) (Payload.wr B.A (B.F.map f) E)
      ((rawEdge r (Y := Y) f A A' E).at () ()) := by
  classical
  have e : deg Y = deg A' - deg A := eq_sub_of_add_eq h.symm.add
  refine ⟨h.add,?_⟩
  unfold rawEdge Posture.write
  change _ = dite _ _ _
  rw [dite_eq_left e]
  congr 1
  unfold Posture.writeCar Car.whiskL stepCar
  dsimp only [Car.mk,Car.arr]
  simp only [worn,Payload.wr, Active.wl, ← AF.map_seq,Active.wr_passive]
  congr 1
  strings

end

variable {I : Type} {M : Machine I} {P : Battery M}

section edge
variable {Y : I → Tokens} (f : StepOp Y P)
  {A B : I → Tokens} (E : Battery M)

lemma plays_edge (i) (e : CatWords (A i) (Y i) (B i)) :
    PlaysEdge (strideEdge f A B E) (Op.ofStep f) i (E i) (A i) (B i) () () :=
  ⟨worn _ _ _, worn _ _ _, writes (M.R i) (f.val i) e (E i)⟩

end edge

section box
variable {n : ℕ} {Y : Fin n → I → Tokens} (f : ∀ j, StepOp (Y j) P)
  {A : Vtx n → I → Tokens} (E : Battery M)

lemma plays_box (i) (e : Paves (fun j => Y j i) (fun v => A v i)) :
    PlaysBox (strideBox f A E).edge (fun j => Op.ofStep (f j)) i (E i)
      (fun v => A v i) (fun _ => ()) :=
  ⟨fun _ => worn _ _ _,fun v w h => writes (M.R i) ((f _).val i) (e v w h) (E i)⟩

end box
