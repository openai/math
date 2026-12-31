module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Book
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pair

/-!
# One-leaf boards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

/-- One variable on a measurable angular region. -/
structure Solo where
  i : ℕ
  s : Cut
  meas : MeasurableSet s
  A : AL

namespace Solo

variable (a : Solo)

def item : Item := ⟨a.A,.leaf a.i a.s a.A⟩

def eval : Ω → a.A := (Paid.leaf a.i a.s a.A).eval

def board : Board :=
  (⊥ : Board).add a.item (by simp [item, Paid.parents])

lemma items : a.board.items = {a.item} := by
  simp [board,Board.items_add,Board.items_bot]

lemma mem : a.item ∈ a.board.items := by rw [items]; exact rfl

lemma slots : a.board.slots = {a.item.slot} := by
  rw [Board.slots,items,image_singleton]

lemma used_slots : a.board.slots ⊆ used {a.i} := by
  rw [slots,singleton_subset_iff,Item.mem_used]
  simp [item,Paid.keys]

lemma disjoint (d : Solo) (h : a.i ≠ d.i) :
    Disjoint a.board.slots d.board.slots :=
  (used_disjoint (disjoint_singleton.mpr h)).mono a.used_slots d.used_slots

lemma support : ReadsOnly a.board.slots a.eval := Board.eval_read a.mem

lemma uses : Uses {a.i} a.eval := a.support.extend a.used_slots

@[implicit_reducible]
def tape : Tape a.board.slots := Tape.single a.item.slot a.slots

lemma tape_comp : a.eval ∘ a.tape.draw = id := funext (Tape.single_draw _ _)

lemma rear_eq (B : Bank) (h : ℝ) :
    rear B a.board h = {test (B.screen a.A a.sᶜ h) a.eval} := by
  ext
  simp [rear,items,item,Paid.rear,trim_eq a.meas,eval]

lemma base_eq (B : Bank) (h δ : ℝ) :
    base B a.board h δ = cap δ (B.screen a.A a.sᶜ h) := by
  rw [board,base_add (by simp [Board.items_bot]),base_bot,zero_add]
  simp [itemCap,item,Paid.rear,trim_eq a.meas,test]

lemma sees_screen {b} (hab : a.board ≤ b) {h} {x : State B.geo X} {n : X → Ω}
    (hx : Ready B b h x n) :
    Sees (B.screen a.A a.sᶜ h) x (a.eval ∘ n) :=
  (hx.shrink hab).actual (test _ _) (by rw [rear_eq]; exact rfl)

variable [B.OK] [TapAPI B]

lemma ready_iff {h} (hh : 0 ≤ h) (x : State B.geo a.A.lab) :
    Ready B a.board h x a.tape.draw ↔ Sees (B.screen a.A a.sᶜ h) x id := by
  constructor
  · intro hx
    erw [← a.tape_comp]
    exact a.sees_screen le_rfl hx
  · intro hx
    refine ⟨hh,low_of_sees
      (hx.mono (B.c_zero_le_screen _ a.meas.compl hh)),?_⟩
    rw [rear_eq]
    rintro _ (rfl : _ = _)
    change Sees (B.screen a.A a.sᶜ h) x (a.eval ∘ a.tape.draw)
    erw [a.tape_comp]; exact hx

end Solo
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
