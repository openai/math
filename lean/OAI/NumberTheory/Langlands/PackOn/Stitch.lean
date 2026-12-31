module

public import OAI.NumberTheory.Langlands.StoragePack
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Comparing two packs

Isomorphisms between two packs on the same book inherit
joins, with commutative monoid laws graded by disjoint union.
For slots, applied to synthesize coherent transport
from a family of isomorphisms just at singleton slots.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PackOn

open scoped Ac
variable {S : Store} {B : ChartBook S} {C D : Ac} [Tensor C] [Tensor D]
  (K L : PackOn B C)
variable {i j k : B.Chart}

def after (F : TFun C D) : PackOn B D where
  bat i := F (K.bat i)
  unit := F.unit.trans (F.iso K.unit)
  ren h := F.iso (K.ren h)
  join h := (F.mul ..).trans (F.iso (K.join h))
  ren_one i := by simp [AF.iso, K.ren_one]
  ren_seq h h' := by simp [AF.iso, ← F.map_seq, K.ren_seq]
  ren_agree h h' hs := by rw [K.ren_agree h h' hs]
  join_ren h hi hj hk := by
    simp only [IsoA.trans, AF.iso, Mor.seq_assoc]
    rw [raₐ% F.mul_nat, ← F.map_seq, ← F.map_seq, K.join_ren h hi hj hk]
  join_assoc h hl h' hr := by
    simp only [IsoA.trans, AF.iso, wl_seq, wr_seq, Mor.seq_assoc]
    rw [raₐ% F.mul_nat_left, raₐ% F.mul_nat_right, ← F.map_seq, ← F.map_seq,
      K.join_assoc h hl h' hr, F.map_seq, raₐ% F.assoc]
  join_unit_left i := by
    simp only [IsoA.trans, AF.iso, wr_seq, Mor.seq_assoc]
    rw [raₐ% F.mul_nat_right, ← F.map_seq, K.join_unit_left, F.lunit]
  join_unit_right i := by
    simp only [IsoA.trans, AF.iso, wl_seq, Mor.seq_assoc]
    rw [raₐ% F.mul_nat_left, ← F.map_seq, K.join_unit_right, F.runit]
  join_braid h := by
    simp only [IsoA.trans, AF.iso]
    rw [← raₐ% F.braid, ← F.map_seq, K.join_braid]

abbrev Needle (i) := IsoA (K.bat i) (L.bat i)

def hook : K.Needle L B.empty := K.unit.symm.trans L.unit

variable {K L}

def stitch (h : B.Split i j k) (x : K.Needle L i) (y : K.Needle L j) : K.Needle L k :=
  (K.join h).symm.trans ((x.tensor y).trans (L.join h))

def turn {m} (h : B.Sends m i j) (x : K.Needle L i) : K.Needle L j :=
  (K.ren h).symm.trans (x.trans (L.ren h))

theorem stitch_hom (h : B.Split i j k) (x : K.Needle L i) (y : K.Needle L j) :
    (K.join h).hom ≫ₐ (stitch h x y).hom =
    x.hom ⊗ₐ y.hom ≫ₐ (L.join h).hom := by
  simp [stitch, IsoA.tensor]

theorem turn_hom {m} (h : B.Sends m i j) (x : K.Needle L i) :
    (K.ren h).hom ≫ₐ (turn h x).hom = x.hom ≫ₐ (L.ren h).hom := by simp [turn]

theorem hook_hom : K.unit.hom ≫ₐ (hook K L).hom = L.unit.hom := by simp [hook]

theorem stitch_comm (h : B.Split i j k) (x : K.Needle L i) (y : K.Needle L j) :
    stitch h x y = stitch h.symm y x := by
  refine IsoA.ext ((K.join h).hom_isIso.cancel_left.mp ?_)
  rw [stitch_hom, ← K.join_braid, ← L.join_braid, Mor.seq_assoc, stitch_hom,
    raₐ% tBraid_nat]

theorem stitch_hook (x : K.Needle L i) :
    stitch (B.split_left i) (hook K L) x = x := by
  refine IsoA.ext ((tLUnit _).hom_isIso.cancel_left.mp ?_)
  conv_lhs =>
    rw [← K.join_unit_left, Mor.seq_assoc, stitch_hom, raₐ% tMap_seq_tMap, hook_hom,
      Mor.aid_seq, ← raₐ% wl_seq_wr, L.join_unit_left, tLUnit_nat]

theorem hook_stitch (x : K.Needle L i) :
    stitch (B.split_right i) x (hook K L) = x :=
  (stitch_comm ..).trans (stitch_hook x)


private theorem left_wire {X Y X' Y' Z : C} (f : Mor X X') (g : Mor Y Y') (e : Mor X' Z) :
    (f ≫ₐ e) ⊗ₐ g = f ⊗ₐ g ≫ₐ e ▷ₐ _ := by
  rw [tMap_seq_tMap, Mor.seq_aid]
private theorem right_wire {X Y X' Y' Z : C} (f : Mor X X') (g : Mor Y Y') (e : Mor Y' Z) :
    f ⊗ₐ (g ≫ₐ e) = f ⊗ₐ g ≫ₐ _ ◁ₐ e := by
  rw [tMap_seq_tMap, Mor.seq_aid]

theorem stitch_assoc {a b c}
    (h : B.Split i j a) (hl : B.Split a k c) (h' : B.Split j k b) (hr : B.Split i b c)
    (x : K.Needle L i) (y : K.Needle L j) (z : K.Needle L k) :
    stitch hl (stitch h x y) z = stitch hr x (stitch h' y z) := by
  refine IsoA.ext ((K.join hl).hom_isIso.cancel_left.mp
    (((K.join h).tensor (.refl _)).hom_isIso.cancel_left.mp ?_))
  dsimp only [IsoA.tensor, IsoA.refl]
  conv_lhs =>
    rw [stitch_hom, raₐ% tMap_seq_tMap, stitch_hom, Mor.aid_seq]
    rw [raₐ% left_wire, L.join_assoc h hl h' hr, raₐ% tAssoc_nat]
  conv_rhs =>
    rw [raₐ% K.join_assoc h hl h' hr, stitch_hom, raₐ% tMap_seq_tMap, stitch_hom,
      Mor.aid_seq, raₐ% right_wire]

theorem turn_stitch {i' j' k' m}
    (hi : B.Sends m i i') (hj : B.Sends m j j') (hk : B.Sends m k k')
    (h : B.Split i j k) (x : K.Needle L i) (y : K.Needle L j) :
    turn hk (stitch h x y) =
    stitch (B.sends_split hi hj hk h) (turn hi x) (turn hj y) := by
  refine IsoA.ext ((K.ren hk).hom_isIso.cancel_left.mp
    ((K.join h).hom_isIso.cancel_left.mp ?_))
  rw [turn_hom, raₐ% stitch_hom, L.join_ren h hi hj hk, raₐ% K.join_ren h hi hj hk,
    stitch_hom, raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap, turn_hom, turn_hom]

theorem turn_hook (m) : turn (B.sends_empty m) (hook K L) = hook K L := by
  refine IsoA.ext ((K.ren (B.sends_empty m)).hom_isIso.cancel_left.mp ?_)
  rw [turn_hom, L.ren_empty, K.ren_empty, Mor.seq_aid, Mor.aid_seq]

theorem turn_one (x : K.Needle L i) : turn (B.sends_one i) x = x := by
  refine IsoA.ext ((K.ren (B.sends_one i)).hom_isIso.cancel_left.mp ?_)
  rw [turn_hom, L.ren_one, K.ren_one, Mor.seq_aid, Mor.aid_seq]

theorem turn_seq {m n} (h : B.Sends m i j) (h' : B.Sends n j k) (x : K.Needle L i) :
    turn h' (turn h x) = turn (B.sends_mul h h') x := by
  refine IsoA.ext ((K.ren (B.sends_mul h h')).hom_isIso.cancel_left.mp ?_)
  rw [turn_hom (B.sends_mul h h'), ← K.ren_seq h h', Mor.seq_assoc, turn_hom, raₐ% turn_hom,
    L.ren_seq]

theorem turn_agree {m n} (h : B.Sends m i j) (h' : B.Sends n i j) (x : K.Needle L i)
    (h₁ : S.Agree (B.loc i) m n) : turn h x = turn h' x := by
  rw [turn, turn, K.ren_agree h h' h₁, L.ren_agree h h' h₁]


theorem eq_hook {x : K.Needle L B.empty}
    (h : stitch (B.split_right B.empty) x x = x) :
    x = hook K L := by
  have hh : x.hom ⊗ₐ x.hom = x.hom ⊗ₐ (hook K L).hom := by
    apply (L.join (B.split_right B.empty)).hom_isIso.cancel_right.mp
    rw [← stitch_hom, ← stitch_hom, h, hook_stitch]
  refine IsoA.ext ((tLUnit _).hom_isIso.cancel_left.mp ?_)
  rw [← tLUnit_nat, ← tLUnit_nat]
  have hv (z : K.Needle L B.empty) :
      tUnit C ◁ₐ z.hom =
        (L.unit.hom ≫ₐ x.inv) ▷ₐ _ ≫ₐ x.hom ⊗ₐ z.hom ≫ₐ L.unit.inv ▷ₐ _ := by
    rw [tMap_seq_tMap x.hom, tMap_seq_tMap, Mor.seq_assoc]
    simp
  rw [hv, hv, hh]

end OAI.NumberTheory.Langlands.PackOn
