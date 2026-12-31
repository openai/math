module

public import OAI.NumberTheory.Langlands.SGBin

/-!
# Mapping monoidal expressions along an SGFun

Simple commutative-square lemmas for constructing natural
identifications of regroupings and permutations.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.SGFun

open scoped SG

variable {G H : SG} (L : SGFun G H)
    {X X' Y Y' Z W : G} {U U' V V' R T : H}

def graft (x : GA U (L X)) (y : GA V (L Y)) : GA (U ⋄₉ V) (L (X ⋄₉ Y)) :=
  x ⊗₉ y ≫₉ L.mul X Y

def Align (x : GA U (L X)) (y : GA V (L Y)) (f : GA X Y) (g : GA U V) : Prop :=
  g ≫₉ y = x ≫₉ L.map f

theorem align_id (x : GA U (L X)) : L.Align x x (.id X) (.id U) := by
  simp [Align]

namespace Align

variable {L} {x : GA U (L X)} {y : GA V (L Y)} {z : GA R (L Z)}
    {f : GA X Y} {g : GA U V}

theorem seq {f' : GA Y Z} {g' : GA V R}
    (h : L.Align x y f g) (h' : L.Align y z f' g') :
    L.Align x z (f ≫₉ f') (g ≫₉ g') := by
  unfold Align at *
  rw [GA.seq_assoc,h',ra₉% h,map_seq]

theorem inv (h : L.Align x y f g) : L.Align y x f.inv g.inv := by
  unfold Align at *
  rw [GA.inv_seq_eq,map_inv,ra₉% h,GA.seq_inv,GA.seq_id]

theorem tensor {x' : GA U' (L X')} {y' : GA V' (L Y')} {f' : GA X' Y'} {g' : GA U' V'}
    (h : L.Align x y f g) (h' : L.Align x' y' f' g') :
    L.Align (L.graft x x') (L.graft y y') (f ⊗₉ f') (g ⊗₉ g') := by
  unfold Align at *
  rw [graft, ← ra₉% GA.tensor_seq, h, h', GA.tensor_seq, GA.seq_assoc,
    mul_nat, graft, GA.seq_assoc]

end Align

variable (x : GA U (L X)) (y : GA V (L Y)) (z : GA R (L Z)) (w : GA T (L W))

theorem align_braid :
    L.Align (L.graft x y) (L.graft y x) (.braid ..) (.braid ..) := by
  unfold Align graft
  rw [← ra₉% GA.braid_nat, GA.seq_assoc, L.braid]

theorem align_assoc :
    L.Align (L.graft (L.graft x y) z) (L.graft x (L.graft y z)) (.assoc ..) (.assoc ..) := by
  unfold Align graft
  conv => lhs; rw [← GA.seq_id x, GA.tensor_seq]
  conv => rhs; rw [← GA.seq_id z, GA.tensor_seq]
  simp only [GA.seq_assoc]
  rw [← ra₉% GA.assoc_nat,L.assoc]

theorem align_lUnit :
    L.Align (L.graft L.unit x) x (.lUnit ..) (.lUnit ..) := by
  unfold Align graft
  conv => rhs; rw [← GA.seq_id x, ← GA.id_seq L.unit, GA.tensor_seq]
  simp only [GA.seq_assoc]
  rw [L.lunit,GA.lUnit_nat]

theorem align_rUnit :
    L.Align (L.graft x L.unit) x (.rUnit ..) (.rUnit ..) := by
  unfold Align graft
  conv => rhs; rw [← GA.seq_id x, ← GA.id_seq L.unit, GA.tensor_seq]
  simp only [GA.seq_assoc]
  rw [L.runit,GA.rUnit_nat]

theorem align_rotate :
    L.Align (L.graft x (L.graft y z)) (L.graft y (L.graft x z))
      (.rotate ..) (.rotate ..) :=
  (L.align_assoc x y z).inv.seq (((L.align_braid x y).tensor (L.align_id z)).seq
    (L.align_assoc y x z))

theorem align_mix4 :
    L.Align (L.graft (L.graft x y) (L.graft z w)) (L.graft (L.graft x z) (L.graft y w))
      (.mix4 ..) (.mix4 ..) :=
  (L.align_assoc ..).seq (((L.align_id x).tensor (L.align_rotate y z w)).seq
    (L.align_assoc ..).inv)

/-- Canonical arrow `L U → L U`. -/
def root (X) : GA (L X) (L X) := .id _

@[simp] theorem graft_root (X Y) : L.graft (L.root X) (L.root Y) = L.mul X Y := by
  simp [graft, root]

theorem align_root (x : GA U (L X)) (f : GA X Y) :
    L.Align x (L.root Y) f (x ≫₉ L.map f) :=
  GA.seq_id _

theorem Align.eq_of_root {x : GA U (L X)} {f : GA X Y} {g : GA U (L Y)}
    (h : L.Align x (L.root Y) f g) :
    g = x ≫₉ L.map f :=
  (GA.seq_id _).symm.trans h

end OAI.NumberTheory.Langlands.SGFun
