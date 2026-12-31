module

public import OAI.NumberTheory.Langlands.Recording.Console.Play.Rules
public import OAI.NumberTheory.Langlands.Recording.Console.Treble

/-! Conditional switches. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open CategoryTheory.Langlands

open scoped Ac

section
variable {C : Ac.{0}} [Tensor C] {X Y : C}

def toggle (x : Mor X X) (q : Mor Y Y) := aid _ + (x - aid _) ⊗ₐ q

variable (x y h : Mor X X) {q r : Mor Y Y}

theorem skip (u : q ≫ₐ r = 0) (v : r ≫ₐ q = 0) :
    toggle x q ≫ₐ (h ⊗ₐ r) ≫ₐ toggle y q = h ⊗ₐ r := by
  simp [toggle,Mor.seq_add,Mor.add_seq,tMap_seq_tMap,u,v]

theorem ahead (u : q ≫ₐ r = r) : toggle x q ≫ₐ (h ⊗ₐ r) = (x ≫ₐ h) ⊗ₐ r := by
  simp [toggle,Mor.add_seq,tMap_seq_tMap,u,Mor.sub_seq,sub_tMap]

theorem swap_in (u : q ≫ₐ r = r) (v : r ≫ₐ q = r) :
    toggle x q ≫ₐ (h ⊗ₐ r) ≫ₐ toggle y q = (x ≫ₐ h ≫ₐ y) ⊗ₐ r := by
  rw [← Mor.seq_assoc,ahead x h u, ← Mor.seq_assoc]
  simp [toggle,Mor.seq_add,tMap_seq_tMap,v,Mor.seq_sub,sub_tMap]

theorem toggle_twice (X2 : x ≫ₐ x = aid _) (Q2 : q ≫ₐ q = q) :
    toggle x q ≫ₐ toggle x q = aid _ := by
  rw [show toggle x q = aid _ + _ from rfl]
  change toggle x q ≫ₐ _ = _
  rw [Mor.seq_add,ahead x _ Q2]
  simp [toggle,Mor.seq_sub,X2,sub_tMap,add_assoc]

end

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C}

def shift (A : Room I C) (x : Row A A) (q : Col A A) : A.End :=
  fun i j => toggle (x i) (q j)

theorem diag_add (f g h k : A.End) :
    diag (f + h) (g + k) = diag f g + diag h k := by
  apply rows <;> simp [chain_add,add_chain]

theorem Play.flip [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {m : Motion I C} {L δ : ℝ} (z : Play m L δ A)
    {x y : Row A A} (hx : ∀ i, x i ≫ₐ x i = aid _) (hy : ∀ i, y i ≫ₐ y i = aid _)
    {q : Col A A} (hq : ∀ j, q j ≫ₐ q j = q j) (f : A.End) :
    m.shear _ (shift A x q ≫ₛ f ≫ₛ shift A y q) ≤ m.shear _ f + 96 * δ := by
  have b : ∀ w : Row A A, (∀ i, w i ≫ₐ w i = aid _) → Back (shift A w q) (shift A w q) := by
    intro w hw
    constructor <;> exact funext fun i => funext fun j => toggle_twice _ (hw i) (hq j)
  refine (z.change (b y hy) (b x hx) f).trans ?_
  have h := z.twice.involution ((b y hy).diag (b x hx)).1
  suffices m.shear _ (diag (shift A y q) (shift A x q)) ≤ 16 * δ by linarith only [this,h]
  have k (w : Row A A) : shift A w q = A.id + knot A A (fun i => w i - aid _) q := rfl
  rw [k,k,diag_add,diag_id,diag_knot]
  refine (z.twice.add ..).trans ?_
  rw [z.twice.left (Local.id _),zero_add]
  exact z.twice.knot_bound ..

end OAI.NumberTheory.Langlands.Recording.Console
