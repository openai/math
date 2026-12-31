module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open PIT
open scoped Ac
variable {I D J : Type} {M : Machine I}

lemma usage {p q : Batch M.N} (d : Rib p q) : p.use = q.use := by
  ext i t
  simp only [Batch.use, Finset.mem_biUnion, Finset.mem_univ, true_and, word]
  exact (d i).reindex.exists_congr fun j => by rw [(d i).degree]

lemma weight_eq {p q : Batch M.N} (d : Rib p q) : weight M p = weight M q := by
  funext i
  exact Fintype.sum_equiv (d i).reindex _ _ fun j =>
    (M.bench i).rank_eq ((M.bench i).F.iso ((d i).iso j))

variable {p q : Sheet M.N D}

lemma lit_back (d : Rib p.box q.box) (e : p.tag = q.tag)
    {s} {h : Heading D J} (k : Lit s h q) : Lit s h p := by
  obtain ⟨⟨m,h⟩,a⟩ := k
  refine ⟨⟨m,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩,e.symm ▸ a⟩
  · rw [e]; exact h.approaches
  · rw [usage d]; exact h.allowed
  · filter_upwards [h.term] with i hi
    intro j
    dsimp only [word]
    rw [e, (d i).degree]
    exact hi _
  · rw [usage d]; exact h.regular
  · filter_upwards [h.badge] with i hi
    exact ⟨fun j => by unfold word; rw [(d i).degree]; exact hi.1 _,hi.2⟩
  · rw [weight_eq d]; exact h.mass


variable (s : Station I) (h : Heading D J)
  (P : Passage M D) (R : Reader M D)

structure Facing (s : Station I) (h : Heading D J) (p q : Sheet M.N D) where
  lace : Lacing p.box q.box
  tag : p.tag = q.tag
  lit : Lit s h q

structure Resonant : Prop extends P.Reads R s h where
  across {p q f} : Lit s h p → Lit s h q → p.tag = q.tag → P.pass false p q f

variable {s h P R}

namespace Facing
variable (d : Facing s h p q)

include d
lemma source : Lit s h p := lit_back d.lace.perm d.tag d.lit

def iso (r : Resonant s h P R) : IsoA (R.obj p) (R.obj q) := by
  have a := d.source
  have b := d.lit
  have x := r.across (f := d.lace.hom) a b d.tag
  have y := r.across (f := d.lace.inv) b a d.tag.symm
  refine ⟨R.map _ _ d.lace.hom, R.map _ _ d.lace.inv, ?_, ?_⟩
  · rw [← (r.seq a b a x y).2, d.lace.pos, (r.id _ a).2]
  · rw [← (r.seq b a b y x).2, d.lace.neg, (r.id _ b).2]


lemma toward {p' q'} (d' : Facing s h p' q') (r : Resonant s h P R)
    {f g} (h : P.pass false q q' g)
    (sq : d.lace.hom.seq g = f.seq d'.lace.hom) :
    P.pass false p p' f ∧
      R.map p p' f ≫ₐ (d'.iso r).hom = (d.iso r).hom ≫ₐ R.map q q' g := by
  have x := r.across (f := d.lace.hom) d.source d.lit d.tag
  have y := r.across (f := d'.lace.inv) d'.lit d'.source d'.tag.symm
  have xy := r.seq d.source d.lit d'.lit x h
  have k := (r.seq d.source d'.lit d'.source xy.1 y).1
  rw [sq, MX.assoc, d'.lace.pos, MX.seq_id] at k
  rw [sq] at xy
  refine ⟨k, ?_⟩
  have z := r.across (f := d'.lace.hom) d'.source d'.lit d'.tag
  exact (r.seq d.source d'.source d'.lit k z).2.symm.trans xy.2

end Facing

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
