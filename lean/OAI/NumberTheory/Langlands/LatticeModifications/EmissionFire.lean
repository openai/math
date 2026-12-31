module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade
public import OAI.NumberTheory.Langlands.StepSum
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Placement of matched packets

If a lens pairs two packets then in particular it gives a placement
comparing their values as objects in the heart.
Then a match of matrices gives a match of evaluated arrows, also when
denominators are employed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT
open scoped Ac

/-- Component computation for a double sum. -/
private theorem component {C : Ac} {I J : Type} [Fintype I] [Fintype J]
    {X : I → C} {Y : J → C} (P : BiproData X) (Q : BiproData Y)
    (f : ∀ i j, Mor (X i) (Y j)) (i j) :
    P.incl i ≫ₐ (∑ k, ∑ l, P.proj k ≫ₐ f k l ≫ₐ Q.incl l) ≫ₐ Q.proj j = f i j := by
  simp only [Mor.sum_seq, Mor.seq_sum, Mor.seq_assoc]
  apply sum_only i
  · apply sum_only j
    · rw [raₐ% P.diag,Q.diag,Mor.seq_aid]
    · intro l h
      rw [Q.off (Ne.symm h)]
      simp
  · intro k h
    apply Finset.sum_eq_zero
    intro _ _
    rw [raₐ% P.off h,Mor.zero_seq]

variable {I J : Type} {H : Heart}

namespace PIT.Machine
variable (M : Machine I) (i : I) (e : (M.bench i).Eye H)

@[instance_reducible]
def flame (p : Pkt (M.N i) Grade) :
    BiproData (fun k => e.eval (M.base i (p.term k))) :=
  e.eval.mapBipro (biproData ..)

variable {p q : Pkt (M.N i) Grade}

abbrev torch (f : Mat (M.R i) (M.bench i).A p q) :=
  e.map (M.fire i f)

theorem flame_fire (f : Mat (M.R i) (M.bench i).A p q) (k l) :
    (M.flame i e p).incl k ≫ₐ M.torch i e f ≫ₐ (M.flame i e q).proj l =
      e.map (f.at k l).eval := by
  simp only [torch, Bench.Eye.map, fire, AF.map_sum, AF.map_seq]
  exact component (M.flame i e p) (M.flame i e q)
    (fun k l => e.map (f.at k l).eval) k l

theorem flame_shank (f : Mat (M.R i) (M.bench i).A p p) {d} (hf : f.Shank d) (k) :
    (M.flame i e p).incl k ≫ₐ M.torch i e f =
      e.map ((M.bench i).A.wr (d k) _) ≫ₐ (M.flame i e p).incl k := by
  apply (M.flame i e p).ext_in
  intro l
  erw [Mor.seq_assoc, flame_fire, Mor.seq_assoc]
  by_cases h : k = l
  · subst l
    erw [hf.diag,BiproData.diag,Mor.seq_aid, Ent.ofEq, Ent.eval,
      Car.act_regrade, Car.act_pure]
  rw [hf.off k l h,BiproData.off _ h,Ent.eval_zero,Bench.Eye.map_zero,Mor.seq_zero]

end PIT.Machine

namespace Lens.Grade

variable [Serre.Available.{0}] {M : Machine I} {i : I} {N : Machine J} {U : UFrame J}
variable {H' : J → Heart} {e : (M.bench i).Eye H}
variable {e' : ∀ j, (N.bench j).Eye (H' j)}
variable {L : Lens e U e'} (C : L.Grade (M.R i) N.R)
variable (p : L.Pkt PIT.Grade)

/-- Packet placement. -/
def clasp : Heart.Clasp L.E (e.eval (M.wire i p.left))
    (fun j => (e' j).eval (N.wire j (p.right j))) :=
  Heart.Clasp.sum (M.flame i e p.left) (fun j => N.flame j (e' j) (p.right j))
    (fun k => L.clasp (C.value (p.term k)))

theorem clasp_into (k : p.idx) :
    (L.clasp (C.value (p.term k))).Rel (C.clasp p)
      (e.eval.map (M.into i p.left k))
      (fun j => (e' j).eval.map (N.into j (p.right j) k)) :=
  Heart.Clasp.rel_incl (M.flame i e p.left) (fun j => N.flame j (e' j) (p.right j))
    (fun k => L.clasp (C.value (p.term k))) k

theorem clasp_off (k : p.idx) :
    (C.clasp p).Rel (L.clasp (C.value (p.term k)))
      (e.eval.map (M.off i p.left k))
      (fun j => (e' j).eval.map (N.off j (p.right j) k)) :=
  Heart.Clasp.rel_proj (M.flame i e p.left) (fun j => N.flame j (e' j) (p.right j))
    (fun k => L.clasp (C.value (p.term k))) k

variable {C p} {q : L.Pkt PIT.Grade}
variable {f : Mat (M.R i) (M.bench i).A p.left q.left}
variable {g : ∀ j, Mat (N.R j) (N.bench j).A (p.right j) (q.right j)}

theorem MatRel.fire (h : C.MatRel p q f g) :
    (C.clasp p).Rel (C.clasp q)
      (e.map (M.fire i f)) (fun j => (e' j).map (N.fire j (g j))) := by
  change Heart.Clasp.Rel _ _ (M.torch i e f) (fun j => N.torch j (e' j) (g j))
  refine Heart.Clasp.sum_rel (M.flame i e p.left)
    (fun j => N.flame j (e' j) (p.right j))
    (fun k => L.clasp (C.value (p.term k)))
    (M.flame i e q.left)
    (fun j => N.flame j (e' j) (q.right j))
    (fun k => L.clasp (C.value (q.term k))) ?_
  intro k l
  erw [Machine.flame_fire, funext (fun j => N.flame_fire j (e' j) (g j) k l)]
  exact (h k l).eval

theorem MatSail.fire {d} (h : C.MatSail p q f d g)
    (a : ∀ j, Mat (N.R j) (N.bench j).A (p.right j) (p.right j))
    (ha : ∀ j, (a j).Shank (d j)) :
    (C.clasp p).Sail (C.clasp q) (e.map (M.fire i f))
      (fun j => (e' j).map (N.fire j (a j)))
      (fun j => (e' j).map (N.fire j (g j))) := by
  change Heart.Clasp.Sail _ _ (M.torch i e f) _ (fun j => N.torch j (e' j) (g j))
  refine Heart.Clasp.sum_sail (M.flame i e p.left)
    (fun j => N.flame j (e' j) (p.right j))
    (fun k => L.clasp (C.value (p.term k)))
    (M.flame i e q.left)
    (fun j => N.flame j (e' j) (q.right j))
    (fun k => L.clasp (C.value (q.term k)))
    (fun k j => (e' j).map ((N.bench j).A.wr (d j k) _)) ?_ ?_ ?_
  · exact fun k => (h.den k).wr (C.v (p.term k).g)
  · exact fun j => N.flame_shank j _ _ (ha j)
  · intro k l
    erw [Machine.flame_fire, funext (fun j => N.flame_fire j (e' j) (g j) k l)]
    exact (h.ent k l).eval

end Lens.Grade
end OAI.NumberTheory.Langlands.LatticeModifications
