module

public import OAI.NumberTheory.Langlands.LatticeModifications.Payload.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Sewing auxiliaries

Prefix an atom by a text (grade with unit auxiliary). Attach the
auxiliary on the right afterwards; this sews up to prefixing by the
desired full atom. Here the sewing isomorphism and naturality on
left-whiskered entries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G}

theorem Payload.wr_lone {V : N} (f : Mor (F X) (F (V ⊗ₒ Y))) :
    via (wr A f (tUnit N)) (tRUnit _).symm (tRUnit _).symm = f := by
  unfold via wr
  simp only [IsoA.symm_hom,IsoA.symm_inv]
  streams A [aid _] <;> strings

namespace Posture

variable {d g' k' : G} {t : Ent R A x y} {a : Posture x g X} {b : Posture y k Y}
variable {f : Mor (F X) (F (R.v h ⊗ₒ Y))}

/-- Pin a new auxiliary onto a posture. -/
@[instance_reducible]
def tack (c : Posture z d Z) (a : Posture x g X) (e : d + g = g') :
    Posture (z.mul x) g' (X ⊗ₒ Z) :=
  (c.mul a e).via (tBraid _ _)

theorem Writes.tack (u : a.Writes b f t) (c : Posture z d Z)
    (e : d + g = g') (e' : d + k = k') :
    (c.tack a e).Writes (c.tack b e') (Payload.wr A f Z) (t.wl z) := by
  unfold Posture.tack
  rw [← Payload.wl_via]
  exact (u.wl c e e').via _ _

/-- Text atom. -/
@[instance_reducible] def stub (N : Ac.{0}) [Tensor N] (d : G) : Atom N G := ⟨d,tUnit N⟩

/-- Pin on a text at no auxiliary cost. -/
@[instance_reducible]
def baste (a : Posture x g X) (e : d + g = g') :
    Posture ((stub N d).mul x) g' X :=
  ((refl _).tack a e).via (tRUnit _).symm

theorem Writes.baste (u : a.Writes b f t)
    (e : d + g = g') (e' : d + k = k') :
    (a.baste e).Writes (b.baste e') f (t.wl (stub N d)) := by
  rw [← Payload.wr_lone (A := A) f]
  exact (u.tack (refl (stub N d)) e e').via _ _

/-- Every entry writes with some payload. -/
theorem writes_some (t : Ent R A x y) :
    ∃ f : Mor (F x.aux) (F (R.v (y.g-x.g) ⊗ₒ y.aux)), (refl x).Writes (refl y) f t := by
  refine ⟨t.arr ≫ₐ F.map (tBraid _ _).inv, add_sub_cancel _ _, ?_⟩
  simp [write,writeCar,refl]
  rw [← F.map_seq]; simp; rfl

def extend {x' : Atom N G} (a : Posture x g X) (a' : Posture x' g (X ⊗ₒ Z))
    (R : Graded N G) : IsoA (x.val R ⊗ₒ Z) (x'.val R) :=
  (((a.iso R).symm.tensor (.refl Z)).trans (tAssoc ..)).trans (a'.iso R)

theorem extend_hom {x' : Atom N G} (a : Posture x g X) (a' : Posture x' g (X ⊗ₒ Z)) :
    (a.extend a' R).hom =
      (a.iso R).inv ▷ₐ Z ≫ₐ (tAssoc _ _ _).hom ≫ₐ (a'.iso R).hom := by
  simp [extend]
  rfl

theorem Writes.into (u : a.Writes b f t) :
    F.map (a.iso R).hom ≫ₐ t.eval =
      Payload.act A f (R.mul u.gain) ≫ₐ F.map (b.iso R).hom := by
  rw [← u.read,Posture.read,Mor.seq_assoc,Mor.seq_assoc,← F.map_seq]; simp

theorem Writes.out (u : a.Writes b f t) :
    t.eval ≫ₐ F.map (b.iso R).inv =
      F.map (a.iso R).inv ≫ₐ Payload.act A f (R.mul u.gain) := by
  rw [← u.read,Posture.read,← Mor.seq_assoc,← F.map_seq]; simp

theorem Writes.extend {x' y' : Atom N G} {t' : Ent R A x' y'}
    {a' : Posture x' g (X ⊗ₒ Z)} {b' : Posture y' k (Y ⊗ₒ Z)}
    (u : a.Writes b f t) (u' : a'.Writes b' (Payload.wr A f Z) t') :
    A.wr t.eval Z ≫ₐ F.map (b.extend b' R).hom =
      F.map (a.extend a' R).hom ≫ₐ t'.eval := by
  simp only [extend_hom, F.map_seq, Mor.seq_assoc]
  rw [← A.wr_passive, ← Mor.seq_assoc, ← A.wr_seq, u.out,A.wr_seq,A.wr_passive,Mor.seq_assoc,
    ← Mor.seq_assoc (A.wr ..), Payload.act_wr, Mor.seq_assoc, u'.into]

/-- Prefix by a text now; auxiliary later. -/
def sew (c : Posture z d Z) (R : Graded N G) (x : Atom N G) :
    IsoA (((stub N d).mul x).val R ⊗ₒ Z) ((z.mul x).val R) :=
  ((refl x).baste rfl).extend (c.tack (refl x) rfl) R

theorem sew_natural (c : Posture z d Z) (t : Ent R A x y) :
    A.wr (t.wl (stub N d)).eval Z ≫ₐ F.map (c.sew R y).hom =
      F.map (c.sew R x).hom ≫ₐ (t.wl z).eval := by
  obtain ⟨_,u⟩ := writes_some t
  exact (u.baste rfl rfl).extend (u.tack c rfl rfl)

end Posture

end OAI.NumberTheory.Langlands.LatticeModifications
