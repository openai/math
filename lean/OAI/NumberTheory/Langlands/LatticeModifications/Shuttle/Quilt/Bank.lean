module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Reroute

/-!
# Matrix support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

variable {S : Store.{0}} {N C : Ac.{0}} [Tensor N] {F : AF N C}
variable {A : Active F} {D : Stored S A}
variable {G : Type} [AddCommGroup G] {R : Graded N G}
variable {x y : Atom N G} {p q : Pkt N G}

variable {t : S.Region} {f : Mat R A p q}

lemma banked_iff :
    Banked D t f ↔ ∀ m n, S.Agree t m n → surf D m f = surf D n f :=
  ⟨fun h _ _ e => Mat.ext fun i j => h i j e,
   fun h i j _ _ e => congrArg (fun f : Mat R A p q => (f.at i j).arr) (h _ _ e)⟩

lemma surf_seq (D : Stored S A) (m : S.Move) {r} (f : Mat R A p q) (g : Mat R A q r) :
    surf D m (f.seq g) = (surf D m f).seq (surf D m g) := by
  have e {x y z} (a : Ent R A x y) (b : Ent R A y z) :
      surge D m (a.seq b) = (surge D m a).seq (surge D m b) :=
    moveCar_seq ..
  apply Mat.ext
  intro i j
  simp only [surf_at,Mat.seq_at,← e]
  let d : Ent R A (p.term i) (r.term j) →+ Ent R A (p.term i) (r.term j) :=
    ⟨⟨surge D m,moveCar_zero D m⟩,fun _ _ => moveCar_add ..⟩
  exact map_sum d _ _

lemma Banked.seq {r} {g : Mat R A q r} (h : Banked D t f) (k : Banked D t g) :
    Banked D t (f.seq g) := by
  rw [banked_iff] at *
  intro m n e
  rw [surf_seq,surf_seq,h m n e,k m n e]

lemma Banked.wr (h : Banked D t f) (r) : Banked D t (f.wr r) := by
  rw [banked_iff] at *
  intro m n e
  rw [surf_wr,surf_wr,h m n e]

lemma Banked.wl (h : Banked D t f) (r) : Banked D t (f.wl r) := by
  rw [banked_iff] at *
  intro m n e
  rw [surf_wl,surf_wl,h m n e]

lemma banked_perm (d : PktPerm p q) : Banked D t (d.hom R A) := by
  intro i j
  by_cases h : d.reindex i = j
  · subst j; rw [PktPerm.hom_same]
    exact supports_ofEq D _ _ (D.supports_passive _ _)
  · rw [PktPerm.hom,Mat.rows_ne _ _ h]
    exact D.supports_zero ..

lemma banked_back (d : PktPerm p q) : Banked D t (d.inv R A) := by
  intro j i
  by_cases h : d.reindex i = j
  · subst j; rw [PktPerm.inv_same]
    exact supports_ofEq D _ _ (D.supports_passive _ _)
  · rw [PktPerm.inv,Mat.cols_ne _ _ h]
    exact D.supports_zero ..

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
