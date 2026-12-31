module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Climb

/-!
Annual assay language
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Supply Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {E : Battery M}
    {n : ℕ} {X : I → Tokens} {Y : Fin n → I → Tokens}

abbrev blade (p : Lamps M) (f : Op X E) (A B : I → Tokens) :=
  fun i => f.spin p i (A i) (B i)

abbrev payNote (P : Plate p) (E : Battery M) (A : I → Tokens) (r : ∀ i, Slip M i) :=
  fun i => P.signedWr i (A i) (r i) (E i)

variable (s : Station I)

/-- Edge assay. -/
def Reach (P Q : Plate p) (f : Op X E) (A B : I → Tokens) (m : I → Marker)
    (r t : ∀ i, Slip M i) :=
  (stampGauge s p m).Blur (fun i => (blade p f A B i).push (payNote P E A r i))
    (payNote Q E B t)

/-- Cube layer assay with given footing A. -/
def Read (P Q : Vtx n → Plate p) (f : ∀ j, Op (Y j) E)
    (A : I → Tokens) (m : I → Marker) (r : ∀ i, Vtx n → Slip M i) (k : ℕ) :=
  let B v := addenda A (fill Y v)
  (stampGauge s p m).Thin fun i => gap _
    (fun a b e => blade p (f e.step.choose) (B a) (B b) i)
    (fun a => payNote (P a) E (B a) (fun i => r i a) i)
    (fun a => payNote (Q a) E (B a) (fun i => r i a) i) k

private theorem blade_step (f : StepOp X E) (A B) (i) :
    blade p (Op.ofStep f) A B i = f.spin p i (A i) (B i) := by
  unfold blade Op.spin Op.act StepOp.spin Op.val Op.ofStep
  erw [Active.wl_passive,← AF.map_seq,Bench.Eye.map_passive]
  rfl

theorem payNote_plain (P : Plate p) (E) (A) (i) :
    payNote P E A (plainPaper M A) i = P.wr i (A i) (E i) :=
  congrArg (fun U => (p i).wr U (E i)) (congrFun (note_plain P A) i)

theorem reach_plain (P Q : Plate p) (f : StepOp X E) (A B m) :
    Reach s P Q (Op.ofStep f) A B m (plainPaper M A) (plainPaper M B) ↔
      Ble s p m (fun i => f.push P i (A i) (B i)) (fun i => Q.wr i (B i) (E i)) := by
  unfold Reach
  rw [show payNote Q _ _ _ = _ from funext (payNote_plain Q E B)]
  simp only [payNote_plain,blade_step]; rfl

abbrev plainCube (M : Machine I) (Y : Fin n → I → Tokens) (A) :=
  fun i v => plainPaper M (addenda A (fill Y v)) i

theorem read_plain (P Q : Vtx n → Plate p) (f : ∀ j, StepOp (Y j) E) (A m k) :
    Read s P Q (fun j => Op.ofStep (f j)) A m (plainCube M Y A) k ↔
      Small s p m (fun i => tooth f P Q i (fun v => A i ∪ fill Y v i) k) := by
  simp only [Read,plainCube,blade_step,payNote_plain]
  rfl

def Receives (need : Vtx n → Prop) (A : I → Tokens) (Y : Fin n → I → Tokens)
    (r : ∀ i, Vtx n → Slip M i) : Prop :=
  ∀ v, need v → Auth s (addenda A (fill Y v)) (fun i => r i v)

variable {s} {A : I → Tokens}

theorem plain_add (a : ∀ᶠ i in s.U.f, (A i).Plain) (x : ∀ᶠ i in s.U.f, (X i).Plain) :
    Auth s (addenda A X) (plainPaper M (addenda A X)) := by
  apply plainAuth
  filter_upwards [a,x] with i p q
  exact fun t m => (Finset.mem_union.mp m).elim (p t) (q t)

theorem receives_plain (a : ∀ᶠ i in s.U.f, (A i).Plain) (q : Quiet s Y) :
    Receives s (fun _ => True) A Y (plainCube M Y A) :=
  fun v _ => plain_add a (quiet_fill q v)

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
