module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space

/-! An action of the diagonal ring on a group, with translations. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED
open scoped Ac Space

variable {C D : Ac} [Space C] [Space D]

/--
An abstract grid indexed by points of the group G.
In the naive model in vector spaces let `X` have formal basis `e p`;
then `mark f` multiplies each coordinate by its `f p`, and
`shift u` sends `e p` to `e (p+u)`.
-/
structure Grid (G : Type) [AddCommGroup G] (X : C) where
  mark : (G → K0) →ₐ[K0] Mor X X
  shift : G → Mor X X
  shift_zero : shift 0 = aid _
  shift_shift u v : shift u ≫ₐ shift v = shift (u + v)
  shift_mark u f : shift u ≫ₐ mark f = mark (fun p => f (p+u)) ≫ₐ shift u

namespace Grid

attribute [simp] shift_zero shift_shift

variable {G : Type} [AddCommGroup G] {X Y : C} (a : Grid G X)

@[simp] lemma mark_apply_one : a.mark 1 = aid X := map_one _
lemma mark_const (x : K0) : a.mark (fun _ => x) = Space.scalar X x :=
  a.mark.commutes x

@[simp] lemma mark_mark (f g) : a.mark f ≫ₐ a.mark g = a.mark (f * g) := by
  rw [mul_comm, map_mul]; rfl

lemma shift_iso (u) : (a.shift u).IsIso :=
  ⟨a.shift (-u), by simp, by simp⟩

/-- Travel by `u` with weights `f`. -/
def move (u f) := a.mark f ≫ₐ a.shift u

@[simp] lemma move_one (u) : a.move u 1 = a.shift u := by rw [move, mark_apply_one, Mor.aid_seq]


@[simp] lemma mark_move (f u g) : a.mark f ≫ₐ a.move u g = a.move u (f * g) := by
  rw [move, ← Mor.seq_assoc, mark_mark]; rfl

lemma shift_move (u v f) : a.shift u ≫ₐ a.move v f = a.move (u + v) (fun p => f (p+u)) := by
  rw [move, ← Mor.seq_assoc, shift_mark, Mor.seq_assoc, shift_shift]; rfl

lemma move_move (u f v g) :
    a.move u f ≫ₐ a.move v g = a.move (u + v) (fun p => f p * g (p+u)) := by
  rw [move, Mor.seq_assoc, shift_move, mark_move]; rfl

def post {Y : D} (h : Mor X X →ₐ[K0] Mor Y Y) : Grid G Y where
  mark := h.comp a.mark
  shift u := h (a.shift u)
  shift_zero := by rw [shift_zero]; exact map_one h
  shift_shift u v := by rw [← shift_shift]; exact (map_mul h ..).symm
  shift_mark u f := by
    show h (a.mark f) * h (a.shift u) = h _ * h _
    rw [← map_mul, ← map_mul, Mor.mul_def, shift_mark]; rfl

def idle (G : Type) [AddCommGroup G] [Subsingleton G] (X : C) : Grid G X where
  mark :=
    { (Space.scalar X).comp (Pi.evalRingHom (fun _ : G => K0) 0) with commutes' := fun _ => rfl }
  shift _ := aid _
  shift_zero := rfl
  shift_shift _ _ := Mor.aid_seq _
  shift_mark u f := by
    rw [Mor.aid_seq, Mor.seq_aid, Subsingleton.elim u 0]
    simp

@[simp] lemma idle_move [Subsingleton G] (u : G) (f : G → K0) :
    (idle G X).move u f = Space.scalar X (f 0) := Mor.seq_aid _

@[simp] lemma post_move {Y : D} (h : Mor X X →ₐ[K0] Mor Y Y) (u f) :
    (a.post h).move u f = h (a.move u f) := (map_mul h ..).symm

def map (F : AF C D) (hf : Linear F) : Grid G (F X) :=
  a.post { F.endHom X with commutes' := fun t => hf t _ }

@[simp] lemma map_move (F : AF C D) (hf : Linear F) (u f) :
    (a.map F hf).move u f = F.map (a.move u f) := a.post_move _ _ _

end Grid

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
