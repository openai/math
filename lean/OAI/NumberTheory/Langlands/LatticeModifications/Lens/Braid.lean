module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionFire
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult

/-!
# Lifting packet wires and their product across a closed lens
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open scoped Ac

variable [Serre.Available.{0}] {J : Type} {U : UFrame J}
variable {H : Heart} {H' : J → Heart}

section

variable {B : Bench} {B' : J → Bench}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {W X Y Z : B.N} {W' X' Y' Z' : ∀ i, (B' i).N}
variable (L : Lens e U e')
variable (w : L.Cross W W') (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')

private lemma pas_interchange :
    L.Pas (L.tensor (L.tensor w x) (L.tensor y z))
      (L.tensor (L.tensor w y) (L.tensor x z))
      (tInterchange ..).hom (fun _ => (tInterchange ..).hom) :=
  let a := ((L.braid x y).tensor (L.pas_aid z)).seq (L.assoc y x z)
  let b := (L.pas_aid w).tensor ((L.assoc_inv x y z).seq a)
  (L.assoc w x (L.tensor y z)).seq (b.seq (L.assoc_inv w y (L.tensor x z)))

variable {L x y}

private lemma pas_sum {D : Type*} (f : D → Mor X Y) (g : ∀ _ : D, ∀ j, Mor (X' j) (Y' j))
    (h : ∀ d, L.Pas x y (f d) (g d)) (s : Finset D) :
    L.Pas x y (∑ d ∈ s, f d) (fun j => ∑ d ∈ s, g d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact L.pas_zero x y
  | insert d s hd ih =>
    simp only [Finset.sum_insert hd]
    exact (h d).add ih

end

namespace Grade

open PIT

variable {I : Type} {M : Machine I} {N : Machine J} {i : I}
variable {e : (M.bench i).Eye H} {e' : ∀ j, (N.bench j).Eye (H' j)}
variable {L : Lens e U e'} (C : L.Grade (M.R i) N.R)

private lemma pas_knot (x y : L.Atom PIT.Grade) :
    L.Pas (L.tensor (C.value x) (C.value y)) (C.value (x.mul y))
      ((M.R i).knot x.left y.left)
      (fun j => (N.R j).knot (x.right j) (y.right j)) :=
  (L.pas_interchange x.cross (C.v x.g) y.cross (C.v y.g)).seq
    ((C.mul rfl).wl (L.tensor x.cross y.cross))

variable (c : L.Closed)
include c

private lemma packet_cross_aux (p : L.Pkt PIT.Grade) :
    ∃ x : L.Cross (M.wire i p.left) (fun j => N.wire j (p.right j)),
      L.clasp x = C.clasp p := by
  -- As in Closed.sumData; keep the clasp equality for the Era strip edge.
  refine c (fun k : p.idx => C.value (p.term k))
    (M.off i p.left) (fun k j => N.into j (p.right j) k) (C.clasp p) ?_
  have hi k := (Heart.Clasp.rel_iff ..).mp (C.clasp_into p k)
  simp_rw [← hi, ← Mor.seq_assoc, ← Mor.sum_seq]
  have t := (L.E.mapBipro (M.flame i e p.left)).total
  exact (congrArg (· ≫ₐ (C.clasp p).iso.hom) t).trans (Mor.aid_seq _)

def spindle (p : L.Pkt PIT.Grade) :
    L.Cross (M.wire i p.left) (fun j => N.wire j (p.right j)) :=
  (C.packet_cross_aux c p).choose

lemma spindle_clasp (p : L.Pkt PIT.Grade) :
    L.clasp (C.spindle c p) = C.clasp p :=
  (C.packet_cross_aux c p).choose_spec

private lemma pas_into (p : L.Pkt PIT.Grade) (k : p.idx) :
    L.Pas (C.value (p.term k)) (C.spindle c p)
      (M.into i p.left k) (fun j => N.into j (p.right j) k) := by
  rw [pas_iff_clasp, spindle_clasp]
  exact C.clasp_into p k

private lemma pas_off (p : L.Pkt PIT.Grade) (k : p.idx) :
    L.Pas (C.spindle c p) (C.value (p.term k))
      (M.off i p.left k) (fun j => N.off j (p.right j) k) := by
  rw [pas_iff_clasp, spindle_clasp]
  exact C.clasp_off p k

private abbrev term (M : Machine I) (i : I) (p q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (M.N i) PIT.Grade)
    (a : (p.mul q).idx) :=
  (M.off i p a.1 ⊗ₐ M.off i q a.2 ≫ₐ
    (M.R i).knot (p.term a.1) (q.term a.2)) ≫ₐ M.into i (p.mul q) a

omit [Serre.Available] c in
private lemma mult_sum (p q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (M.N i) PIT.Grade) :
    M.mult i p q = ∑ a, term M i p q a := by
  unfold term
  have t : ∑ a : (p.mul q).idx, M.off i (p.mul q) a ≫ₐ M.into i (p.mul q) a =
      aid (M.wire i (p.mul q)) :=
    bipro.total _
  calc
    _ = ∑ a : (p.mul q).idx,
        M.mult i p q ≫ₐ M.off i (p.mul q) a ≫ₐ M.into i (p.mul q) a := by
      rw [← Mor.seq_sum, t, Mor.seq_aid]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨a,b⟩ _
      rw [← Mor.seq_assoc, Machine.mult_off]

lemma pas_mult (p q : L.Pkt PIT.Grade) :
    L.Pas (L.tensor (C.spindle c p) (C.spindle c q)) (C.spindle c (p.mul q))
      (M.mult i p.left q.left) (fun j => N.mult j (p.right j) (q.right j)) := by
  simp_rw [mult_sum]
  refine pas_sum (term M i p.left q.left) (fun a j => term N j (p.right j) (q.right j) a)
    (y := C.spindle c (p.mul q)) ?_ Finset.univ
  intro a
  exact (((C.pas_off c p a.1).tensor (C.pas_off c q a.2)).seq (C.pas_knot (p.term a.1) (q.term a.2))).seq
      (C.pas_into c (p.mul q) a)

end Grade

end OAI.NumberTheory.Langlands.LatticeModifications.Lens
