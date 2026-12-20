module

public import OAI.NumberTheory.ShaFiniteness.Op.VPlace

/-!
# Syntax of vertical lattice histories

The history is a list, with the **last** move at the **head**. Places and depths are concrete;
the cuts may be in any type (useful e.g. to index history templates and interpret them in
different worlds).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness

universe u

/-- A move on vertical lattices. -/
@[ext] structure Move (K : Type) [Field K] (L : Type u) where
  v : AllVPlace K
  d : ℝ
  nonneg : 0 ≤ d
  X : L

/-- Reverse chronological! -/
abbrev History (K : Type) [Field K] (L : Type u) := List (Move K L)

variable {K : Type} [Field K] {L M N : Type*}

namespace Move

/-- Weighted depth. -/
def cost (m : Move K L) : ℝ := m.v.2.weight * m.d

theorem cost_nonneg [NumberField K] (m : Move K L) : 0 ≤ m.cost :=
  mul_nonneg m.v.2.weight_pos.le m.nonneg

def map (f : L → M) (m : Move K L) : Move K M :=
  { m with X := f m.X }

@[simp] theorem map_v (f : L → M) (m : Move K L) : (m.map f).v = m.v := rfl

@[simp] theorem map_d (f : L → M) (m : Move K L) : (m.map f).d = m.d := rfl

@[simp] theorem map_X (f : L → M) (m : Move K L) : (m.map f).X = f m.X := rfl

@[simp] theorem cost_map (f : L → M) (m : Move K L) : (m.map f).cost = m.cost := rfl

end Move

namespace History

def instCut (f : L → M) (B : History K L) : History K M :=
  B.map (Move.map f)

@[simp] theorem instCut_nil (f : L → M) : instCut (K := K) f [] = [] := rfl

@[simp] theorem instCut_cons (f : L → M) (m : Move K L) (B : History K L) :
    instCut f (m :: B) = m.map f :: B.instCut f := rfl

@[simp] theorem instCut_append (f : L → M) (B C : History K L) :
    instCut f (B ++ C) = B.instCut f ++ C.instCut f := List.map_append

@[simp] theorem instCut_id (B : History K L) : B.instCut id = B :=
  List.map_id B

theorem instCut_instCut (g : M → N) (f : L → M) (B : History K L) :
    (B.instCut f).instCut g = B.instCut (g ∘ f) :=
  List.map_map

/-- All steps on cuts satisfying a predicate. -/
def On (P : L → Prop) (B : History K L) : Prop :=
  ∀ m ∈ B, P m.X

theorem On.imp {P Q : L → Prop} {B : History K L}
    (h : B.On P) (hq : ∀ x, P x → Q x) : B.On Q :=
  fun m hm => hq _ (h m hm)

@[simp] theorem on_nil (P : L → Prop) : On (K := K) P [] := by
  simp [On]

@[simp] theorem on_cons (P : L → Prop) (m : Move K L) (B : History K L) :
    On P (m :: B) ↔ P m.X ∧ B.On P := List.forall_mem_cons

theorem On.head {P : L → Prop} {m : Move K L} {B : History K L}
    (h : On P (m :: B)) : P m.X :=
  ((on_cons ..).mp h).1

theorem On.tail {P : L → Prop} {m : Move K L} {B : History K L}
    (h : On P (m :: B)) : B.On P :=
  ((on_cons ..).mp h).2

theorem On.cons {P : L → Prop} {m : Move K L} {B : History K L}
    (h : B.On P) (hm : P m.X) : On P (m :: B) :=
  (on_cons ..).mpr ⟨hm, h⟩

@[simp] theorem on_append (P : L → Prop) (B C : History K L) :
    On P (B ++ C) ↔ B.On P ∧ C.On P := List.forall_mem_append

@[simp] theorem on_and (P Q : L → Prop) (B : History K L) :
    B.On (fun x => P x ∧ Q x) ↔ B.On P ∧ B.On Q := by simp [On, forall_and]

@[simp] theorem on_instCut (f : L → M) (P : M → Prop) (B : History K L) :
    (B.instCut f).On P ↔ B.On (fun x => P (f x)) := by
  simp [On, instCut]

/-- All steps at places satisfying a predicate. -/
def At (P : AllVPlace K → Prop) (B : History K L) : Prop :=
  ∀ m ∈ B, P m.v

theorem At.imp {P Q : AllVPlace K → Prop} {B : History K L}
    (h : B.At P) (hq : ∀ x, P x → Q x) : B.At Q :=
  fun m hm => hq _ (h m hm)

@[simp] theorem at_nil (P : AllVPlace K → Prop) : At (L := L) P [] := by
  simp [At]

@[simp] theorem at_cons (P : AllVPlace K → Prop) (m : Move K L) (B : History K L) :
    At P (m :: B) ↔ P m.v ∧ B.At P := List.forall_mem_cons

theorem At.head {P : AllVPlace K → Prop} {m : Move K L} {B : History K L}
    (h : At P (m :: B)) : P m.v :=
  ((at_cons ..).mp h).1

theorem At.tail {P : AllVPlace K → Prop} {m : Move K L} {B : History K L}
    (h : At P (m :: B)) : B.At P :=
  ((at_cons ..).mp h).2

theorem At.cons {P : AllVPlace K → Prop} {m : Move K L} {B : History K L}
    (h : B.At P) (hm : P m.v) : At P (m :: B) :=
  (at_cons ..).mpr ⟨hm, h⟩

@[simp] theorem at_append (P : AllVPlace K → Prop) (B C : History K L) :
    At P (B ++ C) ↔ B.At P ∧ C.At P := List.forall_mem_append

@[simp] theorem at_and (P Q : AllVPlace K → Prop) (B : History K L) :
    B.At (fun x => P x ∧ Q x) ↔ B.At P ∧ B.At Q := by simp [At, forall_and]

@[simp] theorem at_instCut (f : L → M) (P : AllVPlace K → Prop) (B : History K L) :
    (B.instCut f).At P ↔ B.At P := by
  simp [At, instCut]

open Filter in
theorem avoids (B : History K L) :
    ∀ᶠ q in cofinite, B.At (fun v => v.1 ≠ q) := by
  induction B with
  | nil => simp
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v.1] with q h hq
    exact h.cons hq.symm

def cost (B : History K L) : ℝ :=
  (B.map Move.cost).sum

@[simp] theorem cost_nil : cost ([] : History K L) = 0 := rfl

@[simp] theorem cost_cons (m : Move K L) (B : History K L) :
    cost (m :: B) = m.cost + B.cost := rfl

@[simp] theorem cost_append (B C : History K L) :
    cost (B ++ C) = B.cost + C.cost := by
  simp [cost]

@[simp] theorem cost_instCut (f : L → M) (B : History K L) :
    (B.instCut f).cost = B.cost := by
  simp only [cost, instCut, List.map_map]
  rfl

theorem cost_nonneg [NumberField K] (B : History K L) : 0 ≤ B.cost := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih => exact add_nonneg m.cost_nonneg ih

end History
end OAI.NumberTheory.ShaFiniteness
