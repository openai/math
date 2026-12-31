module

public import OAI.NumberTheory.Langlands.Stock.Tandem
public import OAI.NumberTheory.Langlands.Fock.Wallpaper

/-!
A graded exterior tensor comes from coherently placing store reserves.

For compatibility with action indexing, we take labels to be all disjoint
pairs of reserve placements. The only restriction this entails is that we
must actually supply action on these placements; in return this will
allow using the action to transport arbitrary active wire arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

open Fock

structure Exterior (S : Store) extends Labels (Tandem S) where
  flip {a b c} (p : PCut a b c) : tag p.flip = (tag p).flip
  diamond {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
      (r : PCut b c bc) (s : PCut a bc abc) :
    Tandem.Diamond (tag p) (tag q) (tag r) (tag s)

variable (L : Exterior S)

def exteriorSym : GrSym (L.toLabels.mul W.pair) where
  assoc _ _ _ _ X Y Z := W.on.iso (tAssoc (W.off X) (W.off Y) (W.off Z))
  braid _ X Y := W.on.iso (tBraid (W.off X) (W.off Y))

private theorem pent (l r) (A X Y Z : K) :
    W.join l (W.F.map (tAssoc A X Y).hom) (aid (W.F Z)) ≫ₐ
      W.F.map (tAssoc _ _ _).hom ≫ₐ
      W.join r (aid (W.F A)) (W.F.map (tAssoc X Y Z).hom) =
    W.F.map (tAssoc _ _ _).hom ≫ₐ W.F.map (tAssoc _ _ _).hom := by
  rw [← W.F.map_aid, ← W.F.map_aid, W.join_passive, W.join_passive]
  simp only [← W.F.map_seq, tPentagon]

private theorem hex (l r) (X Y Z : K) :
    W.F.map (tAssoc X Y Z).hom ≫ₐ W.F.map (tBraid _ _).hom ≫ₐ W.F.map (tAssoc _ _ _).hom =
    W.join l (W.F.map (tBraid X Y).hom) (aid (W.F Z)) ≫ₐ W.F.map (tAssoc _ _ _).hom ≫ₐ
      W.join r (aid (W.F Y)) (W.F.map (tBraid X Z).hom) := by
  rw [← W.F.map_aid, ← W.F.map_aid, W.join_passive, W.join_passive]
  simp only [← W.F.map_seq, tHexagon]

private theorem symmetry_ (X Y : K) :
    W.F.map (tBraid X Y).hom ≫ₐ W.F.map (tBraid Y X).hom = aid _ := by
  rw [← W.F.map_seq, tSymmetry, W.F.map_aid]

private theorem braid_ {a b c} (p : PCut a b c)
    {X X' Y Y'} (f : W.arr X X') (g : W.arr Y Y') :
    W.join (L.tag p) f g ≫ₐ W.F.map (tBraid _ _).hom =
    W.F.map (tBraid _ _).hom ≫ₐ W.join (L.tag p.flip) g f := by
  rw [L.flip p,W.join_braid]

theorem exterior_coherent : (W.exteriorSym L).Coherent where
  assoc_nat p q r s _ _ _ _ _ _ f g h :=
    W.join_assoc (L.diamond p q r s) (W.realize.map f) (W.realize.map g) (W.realize.map h)
  braid_nat p _ _ _ _ f g := braid_ W L p (W.realize.map f) (W.realize.map g)
  pentagon _ _ _ _ _ _ _ x _ z A X Y Z :=
    pent W (L.tag x) (L.tag z) (W.off A) (W.off X) (W.off Y) (W.off Z)
  hexagon _ q _ _ _ u X Y Z :=
    hex W (L.tag q) (L.tag u) (W.off X) (W.off Y) (W.off Z)
  symmetry _ X Y := symmetry_ W (W.off X) (W.off Y)

end OAI.NumberTheory.Langlands.Stock
