module

public import OAI.NumberTheory.Langlands.LabelCat.Backend.LabelCatMatrix

/-!
# Tensoring matrices of labelled arrows

We use sparse-row calculations for coherence, so transporting entry
types along equalities of indices can be avoided.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabelCat.Backend

universe u v w
open scoped Ac SG


variable {C : Ac.{u}} [Tensor C] {G : SG.{v,w}}

namespace Mat

open scoped Entry

variable {A A' A'' B B' B'' D D' : Arr C G}

@[instance_reducible]
def unit : Arr C G :=
  ⟨.atom, fun _ => 1⟩

@[instance_reducible]
def prod (A B : Arr C G) : Arr C G :=
  ⟨.prod A.shape B.shape, fun i => A.key i.1 * B.key i.2⟩

def pair (f : Mat A A') (g : Mat B B') : Mat (prod A B) (prod A' B') :=
  fun i j => f i.1 j.1 ⊠ₑ g i.2 j.2

theorem Row.pair {f : Mat A A'} {g : Mat B B'} {i i' j j' x y}
    (hf : Row f i j x) (hg : Row g i' j' y) :
    Row (pair f g) (i,i') (j,j') (x ⊠ₑ y) := by
  have hx := hf.eq; have hy := hg.eq
  subst x y
  refine ⟨rfl, ?_⟩
  rintro ⟨k,k'⟩ h
  change f i k ⊠ₑ g i' k' = 0
  by_cases hj : k = j
  · have hj' : k' ≠ j' := by rintro rfl; subst k; exact h rfl
    rw [hg.zero _ hj', Entry.pair_zero]
  · rw [hf.zero _ hj, Entry.zero_pair]


theorem pair_id (A B : Arr C G) :
    pair (id A) (id B) = id (prod A B) := by
  funext i
  exact ((row_id A i.1).pair (row_id B i.2)).ext (row_id _ _) (Entry.pair_id _ _)

theorem add_pair (f f' : Mat A A') (g : Mat B B') :
    pair (f + f') g = pair f g + pair f' g := by
  funext i j; exact Entry.add_pair (f i.1 j.1) (f' i.1 j.1) (g i.2 j.2)

theorem pair_add (f : Mat A A') (g g' : Mat B B') :
    pair f (g + g') = pair f g + pair f g' := by
  funext i j; exact Entry.pair_add (f i.1 j.1) (g i.2 j.2) (g' i.2 j.2)

theorem pair_seq (f : Mat A A') (f' : Mat A' A'') (g : Mat B B') (g' : Mat B' B'') :
    pair (seq f f') (seq g g') = seq (pair f g) (pair f' g') := by
  funext i j
  change (∑ k, f i.1 k ≫ₑ f' k j.1) ⊠ₑ (∑ k, g i.2 k ≫ₑ g' k j.2) =
    ∑ k : A'.Ix × B'.Ix, f i.1 k.1 ⊠ₑ g i.2 k.2 ≫ₑ f' k.1 j.1 ⊠ₑ g' k.2 j.2
  rw [Entry.sum_pair, Fintype.sum_prod_type]
  simp only [Entry.pair_sum, Entry.pair_seq]

def assoc (A B D : Arr C G) : Perm (prod (prod A B) D) (prod A (prod B D)) where
  s := Equiv.prodAssoc _ _ _
  gate i := Entry.assoc (A.key i.1.1) (B.key i.1.2) (D.key i.2)

def braid (A B : Arr C G) : Perm (prod A B) (prod B A) where
  s := Equiv.prodComm _ _
  gate i := Entry.braid (A.key i.1) (B.key i.2)

def lUnit (A : Arr C G) : Perm (prod unit A) A where
  s := ⟨Prod.snd, fun i => (PUnit.unit, i), fun _ => rfl, fun _ => rfl⟩
  gate i := Entry.lUnit (A.key i.2)

def rUnit (A : Arr C G) : Perm (prod A unit) A where
  s := ⟨Prod.fst, fun i => (i, PUnit.unit), fun _ => rfl, fun _ => rfl⟩
  gate i := Entry.rUnit (A.key i.1)

theorem assoc_nat (f : Mat A A') (g : Mat B B') (h : Mat D D') :
    seq (pair (pair f g) h) (assoc A' B' D').hom =
      seq (assoc A B D).hom (pair f (pair g h)) := by
  apply Perm.square
  intro i j
  exact Entry.assoc_nat (f i.1.1 j.1.1) (g i.1.2 j.1.2) (h i.2 j.2)

theorem braid_nat (f : Mat A A') (g : Mat B B') :
    seq (pair f g) (braid A' B').hom = seq (braid A B).hom (pair g f) := by
  apply Perm.square
  intro i j
  exact Entry.braid_nat (f i.1 j.1) (g i.2 j.2)

theorem lUnit_nat (f : Mat A A') :
    seq (pair (id unit) f) (lUnit A').hom = seq (lUnit A).hom f := by
  apply Perm.square
  rintro ⟨_,i⟩ ⟨_,j⟩
  let u : Arr C G := unit
  change id u PUnit.unit PUnit.unit ⊠ₑ f i j ≫ₑ (Entry.lUnit _).hom =
    (Entry.lUnit _).hom ≫ₑ f i j
  rw [(row_id ..).eq]
  exact Entry.lUnit_nat (f i j)

theorem rUnit_nat (f : Mat A A') :
    seq (pair f (id unit)) (rUnit A').hom = seq (rUnit A).hom f := by
  apply Perm.square
  rintro ⟨i,_⟩ ⟨j,_⟩
  let u : Arr C G := unit
  change f i j ⊠ₑ id u PUnit.unit PUnit.unit ≫ₑ (Entry.rUnit _).hom =
    (Entry.rUnit _).hom ≫ₑ f i j
  rw [(row_id ..).eq]
  exact Entry.rUnit_nat (f i j)

theorem pentagon (A B D E : Arr C G) :
    seq (pair (assoc A B D).hom (id E))
      (seq (assoc A (prod B D) E).hom (pair (id A) (assoc B D E).hom)) =
    seq (assoc (prod A B) D E).hom (assoc A B (prod D E)).hom := by
  funext ix
  rcases ix with ⟨⟨⟨i,j⟩,k⟩,l⟩
  have h₁ :=
    (((assoc A B D).row ((i,j),k)).pair (row_id E l)).seq
      (((assoc A (prod B D) E).row ((i,(j,k)),l)).seq
        ((row_id A i).pair ((assoc B D E).row ((j,k),l))))
  have h₂ :=
    ((assoc (prod A B) D E).row (((i,j),k),l)).seq
      ((assoc A B (prod D E)).row ((i,j),(k,l)))
  exact h₁.ext h₂ (Entry.pentagon (A.key i) (B.key j) (D.key k) (E.key l))

theorem symmetry (A B : Arr C G) :
    seq (braid A B).hom (braid B A).hom = id (prod A B) := by
  funext ix
  rcases ix with ⟨i,j⟩
  exact (((braid A B).row (i,j)).seq ((braid B A).row (j,i))).ext (row_id ..)
    (Entry.symmetry (A.key i) (B.key j))

theorem hexagon (A B D : Arr C G) :
    seq (assoc A B D).hom
      (seq (braid A (prod B D)).hom (assoc B D A).hom) =
    seq (pair (braid A B).hom (id D))
      (seq (assoc B A D).hom (pair (id B) (braid A D).hom)) := by
  funext ix
  rcases ix with ⟨⟨i,j⟩,k⟩
  have h₁ :=
    ((assoc A B D).row ((i,j),k)).seq
      (((braid A (prod B D)).row (i,(j,k))).seq ((assoc B D A).row ((j,k),i)))
  have h₂ :=
    (((braid A B).row (i,j)).pair (row_id D k)).seq
      (((assoc B A D).row ((j,i),k)).seq ((row_id B j).pair ((braid A D).row (i,k))))
  exact h₁.ext h₂ (Entry.hexagon (A.key i) (B.key j) (D.key k))

theorem triangle (A B : Arr C G) :
    seq (assoc A unit B).hom (pair (id A) (lUnit B).hom) =
      pair (rUnit A).hom (id B) := by
  funext ix
  rcases ix with ⟨⟨i,o⟩,j⟩
  have h₁ := ((assoc A unit B).row ((i,o),j)).seq ((row_id A i).pair ((lUnit B).row (o,j)))
  have h₂ := ((rUnit A).row (i,o)).pair (row_id B j)
  exact h₁.ext h₂ (Entry.triangle (A.key i) (B.key j))

instance : Tensor (cat C G) where
  tObj := prod
  tMap := pair
  tMap_aid := pair_id
  tMap_seq := pair_seq
  add_tMap := add_pair
  tMap_add := pair_add
  tAssoc A B D := (assoc A B D).iso
  tAssoc_nat := assoc_nat
  tPentagon := pentagon
  tBraid A B := (braid A B).iso
  tBraid_nat := braid_nat
  tSymmetry := symmetry
  tHexagon := hexagon
  tUnit := unit
  tLUnit A := (lUnit A).iso
  tRUnit A := (rUnit A).iso
  tLUnit_nat := lUnit_nat
  tRUnit_nat := rUnit_nat
  tTriangle := triangle

end Mat
end OAI.NumberTheory.Langlands.LabelCat.Backend
