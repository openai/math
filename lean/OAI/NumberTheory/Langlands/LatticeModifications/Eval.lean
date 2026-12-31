module

public import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Evaluation on packets

A packet evaluates in the passive category; a raw matrix
evaluates to an active arrow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable (R : Graded N G)

namespace Pkt

variable {C : Ac}
variable (p : Pkt N G)

def val := bipro fun i => (p.term i).val R

def incl (i : p.idx) : Mor ((p.term i).val R) (p.val R) :=
  bipro.incl (fun i => (p.term i).val R) i

def proj (i : p.idx) : Mor (p.val R) ((p.term i).val R) :=
  bipro.proj (fun i => (p.term i).val R) i

@[instance_reducible]
def bipro : BiproData (fun i => (p.term i).val R) :=
  { biproData _ with obj := p.val R, incl := p.incl R, proj := p.proj R }

@[instance_reducible]
def sum (F : AF N C) : BiproData (fun i => F ((p.term i).val R)) :=
  { F.mapBipro (p.bipro R) with
    obj := F (p.val R)
    incl i := F.map (p.incl R i)
    proj i := F.map (p.proj R i) }

@[simp] theorem diag (i) :
    p.incl R i ≫ₐ p.proj R i = aid _ := (p.bipro R).diag _

theorem off {i j} (h : i ≠ j) :
    p.incl R i ≫ₐ p.proj R j = 0 := (p.bipro R).off h

theorem total :
    ∑ i, p.proj R i ≫ₐ p.incl R i = aid _ := (p.bipro R).total

@[simp] theorem map_diag (F : AF N C) (i) :
    F.map (p.incl R i) ≫ₐ F.map (p.proj R i) = aid _ :=
  (p.sum R F).diag _

theorem map_off (F : AF N C) {i j} (h : i ≠ j) :
    F.map (p.incl R i) ≫ₐ F.map (p.proj R j) = 0 :=
  (p.sum R F).off h

theorem map_total (F : AF N C) :
    ∑ i, F.map (p.proj R i) ≫ₐ F.map (p.incl R i) = aid _ :=
  (p.sum R F).total

variable {p R} {F : AF N C} {Y : C}

theorem map_ext_in {f g : Mor Y (F (p.val R))}
    (h : ∀ i, f ≫ₐ F.map (p.proj R i) = g ≫ₐ F.map (p.proj R i)) : f = g :=
  (p.sum R F).ext_in h

theorem map_ext_out {f g : Mor (F (p.val R)) Y}
    (h : ∀ i, F.map (p.incl R i) ≫ₐ f = F.map (p.incl R i) ≫ₐ g) : f = g :=
  (p.sum R F).ext_out h

theorem cell_ext {q : Pkt N G} {f g : Mor (F (p.val R)) (F (q.val R))}
    (h : ∀ i j, F.map (p.incl R i) ≫ₐ f ≫ₐ F.map (q.proj R j) =
      F.map (p.incl R i) ≫ₐ g ≫ₐ F.map (q.proj R j)) : f = g :=
  map_ext_in fun j => map_ext_out fun i => h i j

end Pkt

namespace Mat

variable {C : Ac.{0}} {F : AF N C} {A : Active F} {R}
variable {p q r : Pkt N G}

def eval (f : Mat R A p q) : Mor (F (p.val R)) (F (q.val R)) :=
  ∑ i, ∑ j, F.map (p.proj R i) ≫ₐ (f.at i j).eval ≫ₐ F.map (q.incl R j)

theorem incl_eval (f : Mat R A p q) (i) :
    F.map (p.incl R i) ≫ₐ f.eval =
      ∑ j, (f.at i j).eval ≫ₐ F.map (q.incl R j) := by
  simp_rw [eval, Mor.seq_sum]
  apply sum_only i
  · simp_rw [raₐ% Pkt.map_diag]
  intro k h
  simp_rw [raₐ% p.map_off R F h, Mor.zero_seq, Finset.sum_const_zero]

@[simp] theorem eval_cell (f : Mat R A p q) (i j) :
    F.map (p.incl R i) ≫ₐ f.eval ≫ₐ F.map (q.proj R j) = (f.at i j).eval := by
  rw [← Mor.seq_assoc, incl_eval, Mor.sum_seq]
  apply sum_only j
  · rw [Mor.seq_assoc, Pkt.map_diag, Mor.seq_aid]
  · intro k h
    rw [Mor.seq_assoc, q.map_off R F h.symm, Mor.seq_zero]

theorem eval_ext (f : Mat R A p q) {g}
    (h : ∀ i j, F.map (p.incl R i) ≫ₐ g ≫ₐ F.map (q.proj R j) = (f.at i j).eval) :
    f.eval = g :=
  Pkt.cell_ext fun i j => by rw [eval_cell, h]

theorem eval_proj (f : Mat R A p q) (j) :
    f.eval ≫ₐ F.map (q.proj R j) =
      ∑ i, F.map (p.proj R i) ≫ₐ (f.at i j).eval := by
  rw [← Mor.aid_seq (f.eval ≫ₐ _), ← p.map_total, Mor.sum_seq]
  simp

@[simp] theorem eval_zero : (0 : Mat R A p q).eval = 0 := by
  apply eval_ext; simp

theorem eval_add (f g : Mat R A p q) : eval (f + g) = f.eval + g.eval := by
  apply eval_ext; simp [Mor.add_seq, Mor.seq_add, add_at, Ent.eval_add]

@[simp] theorem eval_neg (f : Mat R A p q) : eval (-f) = -f.eval :=
  eq_neg_of_add_eq_zero_left (by rw [← eval_add, neg_add_cancel, eval_zero])

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → Mat R A p q) :
    eval (∑ i ∈ s, f i) = ∑ i ∈ s, (f i).eval :=
  apply_sum_additive _ eval_add s f

@[simp] theorem eval_id (R : Graded N G) (A : Active F) (p : Pkt N G) :
    (id R A p).eval = aid _ := by
  apply eval_ext; intro i j
  by_cases h : i = j
  · subst j; simp
  · rw [id_ne _ _ _ h, Mor.aid_seq, p.map_off R F h, Ent.eval_zero]

@[simp] theorem eval_seq (f : Mat R A p q) (g : Mat R A q r) :
    (f.seq g).eval = f.eval ≫ₐ g.eval := by
  apply eval_ext; intro i k
  rw [Mor.seq_assoc, ← Mor.seq_assoc (F.map _), incl_eval, Mor.sum_seq,
    seq_at, apply_sum_additive Ent.eval Ent.eval_add]
  simp

theorem incl_eval_rows (φ : p.idx → q.idx)
    (f : ∀ i, Ent R A (p.term i) (q.term (φ i))) (i) :
    F.map (p.incl R i) ≫ₐ eval (rows φ f) =
      (f i).eval ≫ₐ F.map (q.incl R (φ i)) := by
  rw [incl_eval]
  apply sum_only (φ i)
  · rw [rows_same]
  · intro j h
    rw [rows_ne _ _ h, Ent.eval_zero, Mor.zero_seq]

theorem eval_cols_proj (φ : q.idx → p.idx)
    (f : ∀ j, Ent R A (p.term (φ j)) (q.term j)) (j) :
    eval (cols φ f) ≫ₐ F.map (q.proj R j) =
      F.map (p.proj R (φ j)) ≫ₐ (f j).eval := by
  rw [eval_proj]
  apply sum_only (φ j)
  · rw [cols_same]
  · intro i h
    rw [cols_ne _ _ h, Ent.eval_zero, Mor.seq_zero]

/-- Evaluation as additive functor. -/
def evalFunctor (R : Graded N G) (A : Active F) : AF (pktAc R A) C where
  obj p := F (Pkt.val R p)
  map f := eval f
  map_aid _ := eval_id ..
  map_seq _ _ := eval_seq ..
  map_add _ _ := eval_add ..

end Mat

end OAI.NumberTheory.Langlands.LatticeModifications
