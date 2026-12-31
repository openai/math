module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Tape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
public import OAI.NumberTheory.Langlands.Mor.MonicOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Width projections

Compose, and are epic, injective on every fitting slot. We can choose
coherent widths (`SlotTower.proj`). No uniqueness of arrows assumed.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

namespace SlotScalar.Projects

variable {t t' t'' : SlotScalar R L} {f : Mor t.base.gen t'.base.gen}

theorem refl (t : SlotScalar R L) : t.Projects t (aid _) where
  width_le := le_rfl
  mult_eq := rfl
  integral := t.base.integral_aid
  push _ := Mor.aid_push _

theorem seq {g : Mor t'.base.gen t''.base.gen} (h : t.Projects t' f) (k : t'.Projects t'' g) :
    t.Projects t'' (f ≫ₐ g) where
  width_le := k.width_le.trans h.width_le
  mult_eq := k.mult_eq.trans h.mult_eq
  integral := h.integral.seq k.integral
  push hb := by rw [Mor.seq_push, h.push (hb.trans k.width_le), k.push hb]

theorem epic (h : t.Projects t' f) (v' : t'.Valid P U) : f.Epic := by
  obtain ⟨B, hb⟩ := exists_small v'.bw v'.width_pos
  obtain ⟨C, hc⟩ := exists_partner hb
  apply Mor.epic_iff_range.mpr
  apply top_unique
  rw [← v'.partners_top hc, ← h.push hb.le, ← h.push hc.right_lt.le]
  exact sup_le (f.push_le_range _) (f.push_le_range _)

theorem monicOn (h : t.Projects t' f) (v : t.Valid P U) (v' : t'.Valid P U)
    (hb : B.mass ≤ t'.width) : f.MonicOn (t.slot B) := by
  rw [Mor.monicOn_iff_rk, h.push hb, v'.rk_slot hb, v.rk_slot (hb.trans h.width_le), h.mult_eq]

end SlotScalar.Projects

namespace SlotTape.Projects

variable {t t' t'' : SlotTape R L X} {f : Mor t.base.gen t'.base.gen}

theorem refl (t : SlotTape R L X) : t.Projects t (aid _) where
  toProjects := SlotScalar.Projects.refl _
  push_cell _ _ := Mor.aid_push _

theorem seq {g : Mor t'.base.gen t''.base.gen} (h : t.Projects t' f) (k : t'.Projects t'' g) :
    t.Projects t'' (f ≫ₐ g) where
  toProjects := h.toProjects.seq k.toProjects
  push_cell hb s := by rw [Mor.seq_push, h.push_cell (hb.trans_le k.width_le), k.push_cell hb]

end SlotTape.Projects

namespace SlotTower

variable {T : ℕ → SlotTape R L X} (v : SlotTower P U T σ) {n m k : ℕ}

/-- Choice for immediate steps. -/
def step (n : ℕ) : Mor (T (n+1)).base.gen (T n).base.gen :=
  (v.projects (Nat.lt_succ_self n)).choose

/-- Composite of immediate steps. -/
def proj (h : n ≤ m) : Mor (T m).base.gen (T n).base.gen :=
  Nat.leRec (motive := fun i _ => Mor (T i).base.gen (T n).base.gen)
    (aid _) (fun {i} _ f => v.step i ≫ₐ f) h

@[simp] theorem proj_self (n : ℕ) : v.proj (le_refl n) = aid _ := by
  rw [proj, Nat.leRec_self]

theorem proj_succ (h : n ≤ m) :
    v.proj (Nat.le_succ_of_le h) = v.step m ≫ₐ v.proj h := by
  rw [proj, Nat.leRec_succ _ _ h]
  rfl

theorem proj_trans (h : n ≤ m) (h' : m ≤ k) : v.proj (h.trans h') = v.proj h' ≫ₐ v.proj h := by
  induction h' using Nat.leRec with
  | refl => rw [proj_self, Mor.aid_seq]
  | le_succ_of_le h' ih =>
    rw [v.proj_succ (h.trans h'), v.proj_succ h', ih, Mor.seq_assoc]

theorem projects_step (n : ℕ) : (T (n+1)).Projects (T n) (v.step n) :=
  (v.projects (Nat.lt_succ_self n)).choose_spec

theorem projects_proj (h : n ≤ m) : (T m).Projects (T n) (v.proj h) := by
  induction h using Nat.leRec with
  | refl => rw [proj_self]; exact .refl _
  | le_succ_of_le h ih => rw [v.proj_succ h]; exact (v.projects_step _).seq ih

theorem epic_proj (h : n ≤ m) : (v.proj h).Epic :=
  (v.projects_proj h).toProjects.epic (v.valid n).toValid

theorem monicOn_proj (h : n ≤ m) (hb : B.mass ≤ (T n).width) :
    (v.proj h).MonicOn ((T m).slot B) :=
  (v.projects_proj h).toProjects.monicOn (v.valid m).toValid (v.valid n).toValid hb

end SlotTower

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
