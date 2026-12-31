module

public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose

/-!
# Creation of a chain with common endpoints

A small API for creation/contraction correspondences via a space
of such chains over the space of input lattices. In particular
for mosaic insertions and reversals.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)}

variable (p k w) in
/-- Data of the space of paths. -/
structure Lobe where
  space : Space k
  base : space ⟶ latSpace p k n E
  path : space ⟶ chain p k w
  path_src : path ≫ chain.src .. = base
  path_tgt : path ≫ chain.tgt .. = base

namespace Lobe

attribute [reassoc (attr := simp)] path_src path_tgt

variable (l : Lobe p k w)

/-- Incidence map on creation. -/
def pairIn : l.space ⟶ pair p k [] w :=
  pair.lift (l.base ≫ chain.nil ..) l.path (by simp) (by rw [chain.tgt_nil]; simp)

/-- Incidence map on contraction. -/
def pairOut : l.space ⟶ pair p k w [] :=
  l.pairIn ≫ pair.swap ..

@[reassoc (attr := simp)] lemma pairIn_fst :
    l.pairIn ≫ pair.fst .. = l.base ≫ chain.nil .. := rfl
@[reassoc (attr := simp)] lemma pairIn_snd : l.pairIn ≫ pair.snd .. = l.path := rfl
@[reassoc (attr := simp)] lemma pairOut_fst : l.pairOut ≫ pair.fst .. = l.path := rfl
@[reassoc (attr := simp)] lemma pairOut_snd :
    l.pairOut ≫ pair.snd .. = l.base ≫ chain.nil .. := rfl

lemma pairIn_src : l.pairIn ≫ pair.fst .. ≫ chain.src .. = l.base := by simp

lemma pairOut_src : l.pairOut ≫ pair.fst .. ≫ chain.src .. = l.base := by simp

variable [BM (Space k)]

def Proper : Prop := BProper l.pairOut

variable [Biv (Space k)]

/-- Contraction. -/
def contract : Op l.path →ₗ[ℚ] Corr p k w [] :=
  Op.postₗ l.pairOut l.pairOut_fst

lemma contract_degree {β : Op l.path} {i : ℤ} (h : β.HasDegree i) :
    (l.contract β).HasDegree i :=
  h.post _

/-- Contract a class against another class creating from the base.
This is pullback of the push of the former to the chain; in case path is mono
it's also the class restricted on support itself. -/
def overlap (β : Op l.path) : Op (𝟙 l.space) :=
  (β.post l.path (Category.comp_id _)).base (.id_vert l.path)

/-- Composite scalar class on the lattice space. -/
def weigh (α : Op l.base) (β : Op l.path) : Op (𝟙 (latSpace p k n E)) :=
  (α.thenAs (l.overlap β) (Category.id_comp _)).post l.base (Category.comp_id _)

lemma overlap_eq (hp : BProper l.path) (β : Op l.path)
    (s : IsPullback (𝟙 _) (𝟙 _) l.path l.path) :
    l.overlap β = β.base s := by
  rw [overlap, Op.post_base _ hp (.id _) _ s (Category.id_comp _) s, Op.post_id _ (.id _)]

variable {l}

omit [Biv (Space k)] in
lemma Proper.out (h : l.Proper) : BProper l.pairOut := h

lemma Proper.into (h : l.Proper) : BProper l.pairIn :=
  h.out.comp (.iso (pair.swap ..))

lemma Proper.path [PairProper p k n E] (h : l.Proper) : BProper l.path := by
  rw [← l.pairOut_fst]
  exact h.out.comp (pair.fst_proper ..)

lemma Proper.base [PairProper p k n E] (h : l.Proper) : BProper l.base := by
  rw [← l.pairIn_src]
  exact h.into.comp ((pair.fst_proper ..).comp (.iso _))

variable (l) [ChainOrientation p k n E]

/-- Creation. -/
def create : Op l.base →ₗ[ℚ] Corr p k [] w :=
  Corr.ofOp l.pairIn l.pairIn_src

/-- Factor through chain orientation. -/
def shrink : Op l.base →ₗ[ℚ] Op l.path :=
  (chain.orient ..).divide l.path_src

variable [ChainOrientationLaws p k n E] [PairProper p k n E]

lemma rel_create (α : Op l.base) :
    Corr.rel (l.create α) = α.post l.pairIn l.pairIn_src :=
  Corr.rel_ofOp ..

lemma create_degree {α : Op l.base} {i : ℤ} (h : α.HasDegree i) :
    (l.create α).HasDegree i := by
  simpa [create] using Corr.ofOp_degree _ l.pairIn_src h

lemma transpose_create (hp : l.Proper) (α : Op l.base) :
    Corr.transpose (l.create α) = l.contract (l.shrink α) := by
  apply Corr.rel_injective
  erw [Corr.rel_transpose, rel_create,
    Op.post_post _ hp.into (.iso _) ((pair.fst_proper ..).rep.comp
      (chain.src_proper ..).rep) _ _ l.pairOut_src,
    Corr.rel, Op.thenAsₗ_apply, contract, Op.postₗ_apply,
    Op.thenAs_post _ _ (chain.src_proper ..).rep hp.out (pair.fst_proper ..).rep
      _ _ l.path_src l.pairOut_src,
    shrink, (chain.orient_strong ..).then_divide hp.path.rep l.path_src]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lobe
