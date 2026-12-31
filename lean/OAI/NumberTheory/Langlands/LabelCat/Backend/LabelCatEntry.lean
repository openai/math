module

public import OAI.NumberTheory.Langlands.LabelCat

/-!
# Homogeneous arrows for the label construction

Between objects carrying a base and a label, an arrow consists of base
arrows indexed by gates with finite support. Composition and tensor
use bilinear extension; this makes a preadditive symmetric monoidal
category. In the next steps we add direct sums via a matrix construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabelCat.Backend

universe u v w
open scoped Ac SG


structure Key (C : Ac.{u}) (G : SG.{v,w}) where
  base : C
  lab : G

variable {C : Ac} {G : SG} {X Y Z X' Y' Z' X'' Y'' W : Key C G}

instance [Tensor C] : Mul (Key C G) :=
  ⟨fun x y => ⟨x.base ⊗ₒ y.base, x.lab ⋄₉ y.lab⟩⟩

instance [Tensor C] : One (Key C G) :=
  ⟨⟨tUnit C, G.one⟩⟩


def Entry (x y : Key C G) := GA x.lab y.lab →₀ Mor x.base y.base

instance : AddCommGroup (Entry X Y) := by unfold Entry; infer_instance

namespace Entry

def single (x y : Key C G) (g : GA x.lab y.lab) : Mor x.base y.base →+ Entry x y :=
  Finsupp.singleAddHom g


theorem single_congr {g g' : GA X.lab Y.lab} {f f' : Mor X.base Y.base}
    (hg : g = g') (hf : f = f') : single X Y g f = single X Y g' f' := by
  rw [hg, hf]

@[elab_as_elim] theorem induction (e : Entry X Y) {motive : Entry X Y → Prop}
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (single : ∀ g f, motive (single X Y g f)) : motive e :=
  Finsupp.induction_linear e zero add single

section Lift

variable {ι κ A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddCommGroup C]
  (f : ι → A → κ → B → C)
  (h₁ : ∀ i a a' j b, f i (a + a') j b = f i a j b + f i a' j b)
  (h₂ : ∀ i a j b b', f i a j (b + b') = f i a j b + f i a j b')

def lift₂ :
    (ι →₀ A) →+ (κ →₀ B) →+ C :=
  Finsupp.liftAddHom fun i =>
    Finsupp.liftAddHom.toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun a j => AddMonoidHom.mk' _ (h₂ i a j)) (by
        intro x y; funext j
        exact AddMonoidHom.ext (fun b => h₁ i x y j b)))

theorem lift₂_single (i a j b) :
    lift₂ f h₁ h₂ (Finsupp.single i a) (Finsupp.single j b) = f i a j b := by
  rw [lift₂, Finsupp.liftAddHom_apply_single]
  exact Finsupp.liftAddHom_apply_single (fun k => AddMonoidHom.mk' _ (h₂ i a k)) j b

end Lift

def id (X : Key C G) : Entry X X := single X X (.id _) (aid _)

def seqHom (X Y Z : Key C G) : Entry X Y →+ Entry Y Z →+ Entry X Z :=
  lift₂ (fun g f g' f' => single X Z (g ≫₉ g') (f ≫ₐ f'))
    (by intros; rw [Mor.add_seq, map_add])
    (by intros; rw [Mor.seq_add, map_add])

def seq (a : Entry X Y) (b : Entry Y Z) : Entry X Z := seqHom X Y Z a b

scoped infixr:80 " ≫ₑ " => seq

@[simp] theorem single_seq (g f g' f') :
    single X Y g f ≫ₑ single Y Z g' f' = single X Z (g ≫₉ g') (f ≫ₐ f') := by
  rw [seq, seqHom]
  exact lift₂_single ..

@[simp] theorem zero_seq (X) (b : Entry Y Z) : (0 : Entry X Y) ≫ₑ b = 0 :=
  map_zero ((seqHom X Y Z).flip b)

@[simp] theorem seq_zero (a : Entry X Y) (Z) : a ≫ₑ (0 : Entry Y Z) = 0 :=
  map_zero (seqHom _ _ _ a)

@[simp] theorem add_seq (a a' : Entry X Y) (b : Entry Y Z) :
    (a + a') ≫ₑ b = (a ≫ₑ b) + (a' ≫ₑ b) :=
  map_add ((seqHom _ _ _).flip b) a a'

@[simp] theorem seq_add (a : Entry X Y) (b b' : Entry Y Z) :
    a ≫ₑ (b + b') = (a ≫ₑ b) + (a ≫ₑ b') :=
  map_add (seqHom _ _ _ a) b b'

theorem sum_seq {ι : Type*} [Fintype ι] (a : ι → Entry X Y) (b : Entry Y Z) :
    (∑ i, a i) ≫ₑ b = ∑ i, (a i ≫ₑ b) :=
  map_sum ((seqHom _ _ _).flip b) _ _

theorem seq_sum {ι : Type*} [Fintype ι] (a : Entry X Y) (b : ι → Entry Y Z) :
    a ≫ₑ (∑ i, b i) = ∑ i, (a ≫ₑ b i) :=
  map_sum (seqHom _ _ _ a) _ _

@[simp] theorem id_seq (a : Entry X Y) : id X ≫ₑ a = a := by
  induction a using induction with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single => simp [id]

@[simp] theorem seq_id (a : Entry X Y) : a ≫ₑ id Y = a := by
  induction a using induction with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single => simp [id]

theorem seq_assoc (a : Entry W X) (b : Entry X Y) (c : Entry Y Z) :
    (a ≫ₑ b) ≫ₑ c = a ≫ₑ b ≫ₑ c := by
  induction a using induction
  · simp
  · rename_i hx hy; simp only [add_seq, hx, hy]
  induction b using induction
  · simp
  · rename_i hx hy; simp only [seq_add, add_seq, hx, hy]
  induction c using induction
  · simp
  · rename_i hx hy; simp only [seq_add, hx, hy]
  simp


/-- A base iso over a single gate witnesses iso here as well. -/
theorem single_inv (X Y : Key C G) (g : GA X.lab Y.lab)
    (f : IsoA X.base Y.base) :
    single X Y g f.hom ≫ₑ single Y X g.inv f.inv = id X ∧
      single Y X g.inv f.inv ≫ₑ single X Y g f.hom = id Y := by
  simp [id]

variable [Tensor C]

def pairHom (X X' Y Y' : Key C G) :
    Entry X X' →+ Entry Y Y' →+ Entry (X*Y) (X'*Y') :=
  lift₂ (fun g f g' f' => single (X*Y) (X'*Y') (g ⊗₉ g') (f ⊗ₐ f'))
    (by intros; rw [add_tMap, map_add])
    (by intros; rw [tMap_add, map_add])

def pair (a : Entry X X') (b : Entry Y Y') : Entry (X*Y) (X'*Y') :=
  pairHom X X' Y Y' a b

scoped infixr:85 " ⊠ₑ " => pair

@[simp] theorem single_pair (g f g' f') :
    single X X' g f ⊠ₑ single Y Y' g' f' = single (X*Y) (X'*Y') (g ⊗₉ g') (f ⊗ₐ f') := by
  rw [pair, pairHom]
  exact lift₂_single ..

@[simp] theorem zero_pair (X X') (b : Entry Y Y') : (0 : Entry X X') ⊠ₑ b = 0 :=
  map_zero ((pairHom X X' Y Y').flip b)

@[simp] theorem pair_zero (a : Entry X X') (Y Y') : a ⊠ₑ (0 : Entry Y Y') = 0 :=
  map_zero (pairHom X X' Y Y' a)

@[simp] theorem add_pair (a a' : Entry X X') (b : Entry Y Y') :
    (a + a') ⊠ₑ b = a ⊠ₑ b + a' ⊠ₑ b :=
  map_add ((pairHom ..).flip b) a a'

@[simp] theorem pair_add (a : Entry X X') (b b' : Entry Y Y') :
    a ⊠ₑ (b + b') = a ⊠ₑ b + a ⊠ₑ b' :=
  map_add (pairHom _ _ _ _ a) b b'

theorem sum_pair {ι : Type*} [Fintype ι] (a : ι → Entry X X') (b : Entry Y Y') :
    (∑ i, a i) ⊠ₑ b = ∑ i, a i ⊠ₑ b :=
  map_sum ((pairHom ..).flip b) _ _

theorem pair_sum {ι : Type*} [Fintype ι] (a : Entry X X') (b : ι → Entry Y Y') :
    a ⊠ₑ (∑ i, b i) = ∑ i, a ⊠ₑ b i :=
  map_sum (pairHom _ _ _ _ a) _ _

@[simp] theorem pair_id (X Y : Key C G) : id X ⊠ₑ id Y = id (X*Y) := by
  simp [id]
  rfl

theorem pair_seq (a : Entry X X') (a' : Entry X' X'') (b : Entry Y Y') (b' : Entry Y' Y'') :
    (a ≫ₑ a') ⊠ₑ (b ≫ₑ b') = a ⊠ₑ b ≫ₑ a' ⊠ₑ b' := by
  induction a using induction
  · simp
  · rename_i hx hy; simp only [add_pair, add_seq, hx, hy]
  induction a' using induction
  · simp
  · rename_i hx hy; simp only [add_pair, seq_add, hx, hy]
  induction b using induction
  · simp
  · rename_i hx hy; simp only [pair_add, add_seq, hx, hy]
  induction b' using induction
  · simp
  · rename_i hx hy; simp only [pair_add, seq_add, hx, hy]
  simp [GA.tensor_seq, tMap_seq]

/-- A single-gate iso. -/
structure Gate (X Y : Key C G) where
  g : GA X.lab Y.lab
  f : IsoA X.base Y.base

-- Gate independent of tensor.

def Gate.hom (p : Gate X Y) : Entry X Y :=
  single _ _ p.g p.f.hom

def Gate.inv (p : Gate X Y) : Entry Y X :=
  single _ _ p.g.inv p.f.inv

def assoc (X Y Z : Key C G) : Gate (X*Y*Z) (X*(Y*Z)) :=
  ⟨GA.assoc X.lab Y.lab Z.lab, tAssoc X.base Y.base Z.base⟩
def braid (X Y : Key C G) : Gate (X*Y) (Y*X) :=
  ⟨GA.braid X.lab Y.lab, tBraid X.base Y.base⟩
def lUnit (X : Key C G) : Gate (1*X) X :=
  ⟨GA.lUnit X.lab, tLUnit X.base⟩
def rUnit (X : Key C G) : Gate (X*1) X :=
  ⟨GA.rUnit X.lab, tRUnit X.base⟩

theorem assoc_nat (a : Entry X X') (b : Entry Y Y') (c : Entry Z Z') :
    (a ⊠ₑ b) ⊠ₑ c ≫ₑ (assoc X' Y' Z').hom = (assoc X Y Z).hom ≫ₑ a ⊠ₑ b ⊠ₑ c := by
  induction a using induction
  · simp
  · rename_i hx hy; simp only [add_pair, add_seq, seq_add, hx, hy]
  induction b using induction
  · simp
  · rename_i hx hy; simp only [pair_add, add_pair, add_seq, seq_add, hx, hy]
  induction c using induction
  · simp
  · rename_i hx hy; simp only [pair_add, add_seq, seq_add, hx, hy]
  simp [assoc, Gate.hom, GA.assoc_nat, tAssoc_nat]

theorem braid_nat (a : Entry X X') (b : Entry Y Y') :
    a ⊠ₑ b ≫ₑ (braid X' Y').hom = (braid X Y).hom ≫ₑ b ⊠ₑ a := by
  induction a using induction
  · simp
  · rename_i hx hy; simp only [add_pair, pair_add, add_seq, seq_add, hx, hy]
  induction b using induction
  · simp
  · rename_i hx hy; simp only [pair_add, add_pair, add_seq, seq_add, hx, hy]
  simp [braid, Gate.hom, GA.braid_nat, tBraid_nat]

theorem lUnit_nat (a : Entry X X') :
    id 1 ⊠ₑ a ≫ₑ (lUnit X').hom = (lUnit X).hom ≫ₑ a := by
  induction a using induction with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single g f =>
      simp [id, lUnit, Gate.hom]
      exact single_congr (GA.lUnit_nat g) (tLUnit_nat f)

theorem rUnit_nat (a : Entry X X') :
    a ⊠ₑ id 1 ≫ₑ (rUnit X').hom = (rUnit X).hom ≫ₑ a := by
  induction a using induction with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single g f =>
      simp [id, rUnit, Gate.hom]
      exact single_congr (GA.rUnit_nat g) (tRUnit_nat f)

theorem pentagon (W X Y Z : Key C G) :
    (assoc W X Y).hom ⊠ₑ id Z ≫ₑ (assoc W (X*Y) Z).hom ≫ₑ id W ⊠ₑ (assoc X Y Z).hom =
      (assoc (W*X) Y Z).hom ≫ₑ (assoc W X (Y*Z)).hom := by
  simp [assoc, Gate.hom, id]
  exact single_congr (GA.pentagon W.lab X.lab Y.lab Z.lab) (tPentagon W.base X.base Y.base Z.base)

theorem symmetry (X Y : Key C G) :
    (braid X Y).hom ≫ₑ (braid Y X).hom = id _ := by
  simp [braid, Gate.hom, id]
  rfl

theorem hexagon (X Y Z : Key C G) :
    (assoc X Y Z).hom ≫ₑ (braid X (Y*Z)).hom ≫ₑ (assoc Y Z X).hom =
      (braid X Y).hom ⊠ₑ id Z ≫ₑ (assoc Y X Z).hom ≫ₑ id Y ⊠ₑ (braid X Z).hom := by
  simp [assoc, braid, Gate.hom, id]
  exact single_congr (GA.hexagon X.lab Y.lab Z.lab) (tHexagon X.base Y.base Z.base)

theorem triangle (X Y : Key C G) :
    (assoc X 1 Y).hom ≫ₑ id X ⊠ₑ (lUnit Y).hom = (rUnit X).hom ⊠ₑ id Y := by
  simp [assoc, lUnit, rUnit, Gate.hom, id]
  exact single_congr (GA.triangle X.lab Y.lab) (tTriangle X.base Y.base)

end Entry
end OAI.NumberTheory.Langlands.LabelCat.Backend
