module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.SubobjectProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Built
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Criteria
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Solve
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Quotient
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Vectors

/-!
# Finite relations on a tree and comparison
-/

section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

open CategoryTheory

section
variable {V : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
  {S : Type} {w : S → ℝ} {X : Node w V}
  {l : ℝ} {M : Type} {A E : X.Act} {r : M → (A ⟶ E)}
  {st : ∀ s, l < w s → Stencil (X.val s A) M}

public theorem tree_relations_passive (b : Built X l r st) (s : S) (hs : l < w s)
    {W : Ac.{0}} [Abel W] [Measured W] [LengthComplete W] {F : AF V W} (h : Passive F) :
    Exact ((st s hs).map F) (fun m => F.map (X.row r s m)) :=
  exact_of_solved ((treeQuotient b s hs).2 F h) (solve b s hs h)

public theorem tree_relations (b : Built X l r st) (s : S) (hs : l < w s) :
    Exact (st s hs) (X.row r s) :=
  tree_relations_passive b s hs Passive.id

end

variable {V : Ac.{0}} {M N : Type} {A B A' B' : V}
  {s : Stencil A M} {s' : Stencil A' N}
  {r : M → Mor A B} {r' : N → Mor A' B'}
  [Abel V] [Measured V]

private lemma exact_fwd (t : Exact s r) (t' : Exact s' r')
    (i : M ≃ N) (f : IsoA A A')
    (h : ∀ ⦃Y⦄ (v : Vec M Y A), Basic s v → Basic s' (fold i (send f.hom v))) :
    Factors r (fun m => f.hom ≫ₐ r' (i m)) := by
  apply (t.factors_iff _).mpr
  intro Y v hv
  have a : Factors r' r' := ⟨aid _, fun _ => (Mor.seq_aid _).symm⟩
  simpa only [dot_fold, dot_send] using (t'.factors_iff _).mp a _ (h v hv)

/-- Exact presentations in a common complete heart with the same
one-edge relations determine each other uniquely. The hypothesis
`h` here records equality of the elementary relations, read (after
the evident transport) as finitely supported vectors. -/
public theorem comparison (t : Exact s r) (t' : Exact s' r')
    (i : M ≃ N) (f : IsoA A A')
    (h : ∀ {Y} (v : Vec M Y A), Basic s v ↔ Basic s' (fold i (send f.hom v))) :
    ∃! g : IsoA B B', ∀ m, r m ≫ₐ g.hom = f.hom ≫ₐ r' (i m) := by
  obtain ⟨p,hp⟩ := exact_fwd t t' i f (fun _ v => (h v).mp)
  have rev : ∀ ⦃Y⦄ (v : Vec N Y A'), Basic s' v → Basic s (fold i.symm (send f.inv v)) := by
    intro Y v hv
    rw [h, send_fold, send_send, f.inv_hom, send_aid, fold_fold]
    simpa only [Equiv.apply_symm_apply, fold_id]
  obtain ⟨q,hq⟩ := exact_fwd t' t i.symm f.symm rev
  change ∀ m, f.hom ≫ₐ r' (i m) = r m ≫ₐ p at hp
  change ∀ n, f.inv ≫ₐ r (i.symm n) = r' n ≫ₐ q at hq
  have pq : p ≫ₐ q = aid B := by
    apply t.generates
    intro m
    rw [← Mor.seq_assoc, ← hp, Mor.seq_assoc, ← hq, i.symm_apply_apply,
      IsoA.hom_inv_seq, Mor.seq_aid]
  have qp : q ≫ₐ p = aid B' := by
    apply t'.generates
    intro n
    rw [← Mor.seq_assoc, ← hq, Mor.seq_assoc, ← hp, i.apply_symm_apply,
      IsoA.inv_hom_seq, Mor.seq_aid]
  refine ⟨⟨p,q,pq,qp⟩, fun m => (hp m).symm, fun _ hg => ?_⟩
  apply IsoA.ext
  exact t.generates (fun m => (hg m).trans (hp m))

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
