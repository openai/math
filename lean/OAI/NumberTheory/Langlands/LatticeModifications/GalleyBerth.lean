module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionFire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyGain
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw

/-! # The packet-value crossing at a closed lens -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens
open PIT
open scoped Ac
variable {I J : Type} [Serre.Available.{0}] {U : UFrame J} {H : Heart} {H' : J → Heart}

section
variable {B : Bench} {B' : J → Bench} {e : B.Eye H} {e' : ∀ j, (B' j).Eye (H' j)}
variable (L : Lens e U e') {W X Y Z : B.N} {W' X' Y' Z' : ∀ j, (B' j).N}
variable (w : L.Cross W W') (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')

lemma tinter :
    L.Pas (L.tensor (L.tensor w x) (L.tensor y z)) (L.tensor (L.tensor w y) (L.tensor x z))
      (tInterchange ..).hom (fun _ => (tInterchange ..).hom) :=
  (L.assoc ..).seq <| ((L.pas_aid w).tensor <|
    (L.assoc_inv x y z).seq <| ((L.braid ..).tensor (L.pas_aid z)).seq (L.assoc ..)).seq
      (L.assoc_inv ..)

variable {L x y}

private lemma pas_change {f g : Mor X Y} {f' g' : ∀ j, Mor (X' j) (Y' j)}
    (a : g = f) (b : ∀ j, g' j = f' j) (p : L.Pas x y g g') :
    L.Pas x y f f' := a ▸ (funext b ▸ p)

lemma pas_sum_family {T : Type} {f : T → Mor X Y}
    {g : T → ∀ j, Mor (X' j) (Y' j)} (h : ∀ t, L.Pas x y (f t) (g t)) (s : Finset T) :
    L.Pas x y (∑ t ∈ s, f t) (fun j => ∑ t ∈ s, g t j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using L.pas_zero x y
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _).add ih
end

namespace Grade

variable {M : Machine I} {i : I} {N : Machine J} {e : (M.bench i).Eye H}
variable {e' : ∀ j, (N.bench j).Eye (H' j)}
variable {L : Lens e U e'} (C : L.Grade (M.R i) N.R) (h : L.Closed)
variable (p q : L.Pkt PIT.Grade)

include h in
lemma via_exists : ∃ x, L.clasp x = C.clasp p := by
  let f := e.eval.seq L.E
  refine h (fun k => C.value (p.term k)) (M.off i p.left)
    (fun k j => N.into j (p.right j) k) _ ?_
  have ht k := (Heart.Clasp.rel_iff ..).mp (C.clasp_into p k)
  simp_rw [← ht, ← Mor.seq_assoc, ← Mor.sum_seq]
  exact (congrArg (· ≫ₐ (C.clasp p).iso.hom) (f.mapBipro (M.data i p.left)).total).trans
    (Mor.aid_seq _)

/-- Crossing realizing the packet placement. -/
def via : L.Cross (M.wire i p.left) (fun j => N.wire j (p.right j)) :=
  (C.via_exists h p).choose

lemma clasp_via : L.clasp (C.via h p) = C.clasp p :=
  (C.via_exists h p).choose_spec

lemma via_into (k) : L.Pas (C.value (p.term k)) (C.via h p)
    (M.into i p.left k) (fun j => N.into j (p.right j) k) := by
  rw [pas_iff_clasp, clasp_via]
  exact C.clasp_into p k

lemma via_off (k) : L.Pas (C.via h p) (C.value (p.term k))
    (M.off i p.left k) (fun j => N.off j (p.right j) k) := by
  rw [pas_iff_clasp, clasp_via]
  exact C.clasp_off p k

lemma via_fire {f g} (hf : C.MatRel p q f g) :
    L.Rel (C.via h p) (C.via h q)
      (M.fire i f) (fun j => N.fire j (g j)) := by
  rw [rel_iff, clasp_via, clasp_via]
  exact hf.fire

omit [Serre.Available] in
private lemma sum_off_into {X : M.N i} (s) (f : Mor X (M.wire i s)) :
    (∑ k, (f ≫ₐ M.off i s k) ≫ₐ M.into i s k) = f := by
  simp_rw [Mor.seq_assoc, ← Mor.seq_sum]
  erw [(M.data i s).total, Mor.seq_aid]

variable {X : M.N i} {X' : ∀ j, N.N j} {x : L.Cross X X'}

lemma via_of_off {f : Mor X (M.wire i p.left)} {g : ∀ j, Mor (X' j) (N.wire j (p.right j))}
    (w : ∀ k, L.Pas x (C.value (p.term k)) (f ≫ₐ M.off i p.left k)
      (fun j => g j ≫ₐ N.off j (p.right j) k)) :
    L.Pas x (C.via h p) f g := by
  have t := pas_sum_family (fun k => (w k).seq (C.via_into h p k)) Finset.univ
  erw [sum_off_into, funext (fun j => sum_off_into _ (g j))] at t
  exact t

lemma pas_knot (a b : L.Atom PIT.Grade) :
    L.Pas (L.tensor (C.value a) (C.value b)) (C.value (a.mul b))
      ((M.R i).knot a.left b.left)
      (fun j => (N.R j).knot (a.right j) (b.right j)) :=
  (L.tinter a.cross (C.v a.g) b.cross (C.v b.g)).seq ((C.mul rfl).wl _)

lemma via_mult : L.Pas (L.tensor (C.via h p) (C.via h q)) (C.via h (p.mul q))
    (M.mult i p.left q.left) (fun j => N.mult j (p.right j) (q.right j)) := by
  apply via_of_off
  rintro ⟨k, l⟩
  erw [M.mult_off, funext (fun j => N.mult_off j (p.right j) (q.right j) k l)]
  exact ((C.via_off h p k).tensor (C.via_off h q l)).seq (C.pas_knot ..)

end Grade

omit [Serre.Available] in
private lemma total_wr_incl {C : Ac} [Tensor C] {T : Type} [Fintype T]
    {X : T → C} {A Z : C} (f : Mor (bipro X ⊗ₒ A) Z) :
    (∑ k, bipro.proj X k ▷ₐ A ≫ₐ bipro.incl X k ▷ₐ A ≫ₐ f) = f := by
  simp_rw [← Mor.seq_assoc, ← Mor.sum_seq]
  erw [((tRight A).mapBipro (biproData X)).total, Mor.aid_seq]

private lemma pas_fit {B : Bench} {B' : J → Bench} {e : B.Eye H} {e' : ∀ j, (B' j).Eye (H' j)}
    {L : Lens e U e'} {X} {X'} (x : L.Cross X X')
    {T : Type} [Fintype T] (a : T → Apron B.N) (a' : ∀ j, T → Apron (B' j).N)
    (u : ∀ k, L.Cross (a k).body (fun j => (a' j k).body))
    (v : ∀ k, L.Cross ((a k).plug X) (fun j => (a' j k).plug (X' j)))
    {p : L.Cross (Apron.sum a).body (fun j => (Apron.sum (a' j)).body)}
    {q : L.Cross ((Apron.sum a).plug X) (fun j => (Apron.sum (a' j)).plug (X' j))}
    (f : ∀ k, L.Pas (L.tensor (u k) x) (v k) ((a k).fit X).hom
      (fun j => ((a' j k).fit (X' j)).hom))
    (r : ∀ k, L.Pas p (u k) (bipro.proj _ k) (fun j => bipro.proj (fun k => (a' j k).body) k))
    (s : ∀ k, L.Pas (v k) q (bipro.incl (fun k => (a k).plug X) k)
      (fun j => bipro.incl (fun k => (a' j k).plug (X' j)) k)) :
    L.Pas (L.tensor p x) q ((Apron.sum a).fit X).hom
      (fun j => ((Apron.sum (a' j)).fit (X' j)).hom) := by
  refine pas_change (total_wr_incl _) (fun _ => total_wr_incl _) ?_
  refine pas_sum_family ?_ _
  intro k
  refine ((r k).wr x).seq ?_
  exact pas_change (Apron.incl_fit_sum _ k).symm (fun _ => (Apron.incl_fit_sum _ k).symm)
    ((f k).seq (s k))

namespace Grade

variable {M : Machine I} {i : I} {N : Machine J} {e : (M.bench i).Eye H}
variable {e' : ∀ j, (N.bench j).Eye (H' j)}
variable {L : Lens e U e'} (C : L.Grade (M.R i) N.R) (h : L.Closed)
variable (s p : L.Pkt PIT.Grade)
variable (g : PIT.Grade) {X Y : M.N i} {X' Y' : ∀ j, N.N j}
variable (x : L.Cross X X') (y : L.Cross Y Y')

open Rollout

omit [Serre.Available] in
private abbrev aproni (M : Machine I) (i) (s p : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (M.N i) PIT.Grade)
    (g) (k : Pos M i s p) :=
  ((Apron.left (s.term k.1.1).aux).extend (p.term k.2).aux).extend
    (last M i s g p k)

private abbrev parts (k : Pos M i s.left p.left) :
    L.Cross (aproni M i s.left p.left g k).body
      (fun j => (aproni N j (s.right j) (p.right j) g k).body) :=
  L.tensor (C.v _) (L.tensor (p.term k.2).cross (s.term k.1.1).cross)

abbrev apronPkt := (s.mul (.single ⟨g, _, _, x⟩)).mul p

private lemma parts_fit (k) :
    L.Pas (L.tensor (C.parts s p g k) x)
      (C.value ((apronPkt s p g x).term k))
      ((aproni M i s.left p.left g k).fit X).hom
      (fun j => ((aproni N j (s.right j) (p.right j) g k).fit (X' j)).hom) := by
  let a := (s.term k.1.1).cross
  let b := (p.term k.2).cross
  let c := C.v ((apronPkt s p g x).term k).g
  have u := (L.assoc b a x).seq (((L.pas_aid (L.tensor a x)).wl b).seq (L.braid ..))
  exact (L.assoc c (L.tensor b a) x).seq ((u.wl c).seq (L.braid ..))

private def seam : L.Cross (apron M i s.left g p.left).body
    (fun j => (apron N j (s.right j) g (p.right j)).body) :=
  (Closed.sum (C.parts s p g) h).choose

private lemma seam_fit :
    L.Pas (L.tensor (C.seam h s p g) x) (C.via h (apronPkt s p g x))
      ((apron M i s.left g p.left).fit X).hom
      (fun j => ((apron N j (s.right j) g (p.right j)).fit (X' j)).hom) := by
  exact pas_fit x (aproni M i s.left p.left g)
    (fun j => aproni N j (s.right j) (p.right j) g)
    (C.parts s p g) (fun k => C.value ((apronPkt s p g x).term k))
    (C.parts_fit s p g x) (Closed.sum (C.parts s p g) h).choose_spec.2
    (C.via_into h (apronPkt s p g x))

abbrev shoulder := C.via h (apronPkt s p g x)

lemma via_step :
    L.Pas (L.tensor (C.shoulder h s p g x) y) (C.shoulder h s p g (L.tensor x y))
      (step M i s.left ⟨g, X⟩ Y p.left).hom
      (fun j => (step N j (s.right j) ⟨g, X' j⟩ (Y' j) (p.right j)).hom) :=
  (((C.seam_fit h s p g x).inv.wr y).seq (L.assoc ..)).seq
    (C.seam_fit h s p g (L.tensor x y))

private lemma via_inn :
    L.Pas (L.tensor x (C.seam h s p g)) (C.shoulder h s p g x)
      ((apron M i s.left g p.left).inn X).hom
      (fun j => ((apron N j (s.right j) g (p.right j)).inn (X' j)).hom) :=
  (L.braid x _).seq (C.seam_fit h s p g x)

lemma via_gain :
    L.Pas (L.tensor x (C.shoulder h s p g L.unit)) (C.shoulder h s p g x)
      (gain M i s.left p.left ⟨g, X⟩).hom
      (fun j => (gain N j (s.right j) (p.right j) ⟨g, X' j⟩).hom) :=
  (((C.via_inn h s p g L.unit).inv.seq (L.lunit _)).wl x).seq (C.via_inn h s p g x)

end Grade
end OAI.NumberTheory.Langlands.LatticeModifications.Lens

namespace OAI.NumberTheory.Langlands.LatticeModifications.Apron
open scoped Ac
variable {N : Ac} [Tensor N] (P : Apron N) (x a : N)

/-- Expressing a spectator step through `gain`. -/
theorem gain_step :
    (P.gain x).hom ▷ₐ a ≫ₐ (P.step x a).hom =
      (tBraid x (P.plug (tUnit _))).hom ▷ₐ a ≫ₐ (tAssoc ..).hom ≫ₐ
      (tBraid ..).inv ≫ₐ (P.gain (x ⊗ₒ a)).hom := by
  have e (y) :
      (P.gain y).hom =
        (tBraid y _).hom ≫ₐ P.refit.hom ▷ₐ y ≫ₐ (P.fit y).hom := by
    unfold gain inn
    simp only [IsoA.trans_hom]
    rw [← Mor.seq_assoc, ← Mor.seq_assoc]
    congr 1
    exact tBraid_nat _ _
  rw [e, e, step, cut, IsoA.trans_hom, IsoA.trans_hom]
  simp only [wr_seq, Mor.seq_assoc]
  erw [((tRight a).iso (P.fit x)).hom_inv_seq, IsoA.inv_hom_seq]
  congr 1
  rw [← Mor.seq_assoc, tAssoc_nat, tMap_aid, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Apron

