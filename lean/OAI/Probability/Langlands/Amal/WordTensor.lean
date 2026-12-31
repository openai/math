module

public import OAI.Probability.Langlands.Amal.Bar.Join
public import OAI.Probability.Langlands.Amal.Words

/-!
# Symmetric tensor laws on graded arrows
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal.Bar

open scoped Ac
open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Tensor A]
variable (X X' Y Y' Z Z' : Bar κ A)

local notation "S" => Slots Λ κ

abbrev emp (κ : Type) (A : Ac.{0}) [Tensor A] : Bar κ A := whole 0 (tUnit A)

local notation "I" => emp κ A

theorem assoc_thread (i : X.ix) (j : Y.ix) (k : Z.ix) :
    Thread (join (join X Y) Z) (join X (join Y Z)) ((i,j),k) (i,(j,k))
      (tAssoc X.b Y.b Z.b).hom :=
  ⟨by simp [add_assoc], tAssoc_nat (X.pr i) (Y.pr j) (Z.pr k)⟩

theorem assoc_straight :
    Straight (join (join X Y) Z) (join X (join Y Z)) (tAssoc X.b Y.b Z.b).hom :=
  fun _ => ⟨_, assoc_thread X Y Z _ _ _⟩

theorem lu_straight : Straight (join I X) X (tLUnit X.b).hom := by
  rintro ⟨⟨⟩, i⟩
  exact ⟨i, zero_add _, tLUnit_nat (X.pr i)⟩

theorem ru_straight : Straight (join X I) X (tRUnit X.b).hom := by
  rintro ⟨i, ⟨⟩⟩
  exact ⟨i, add_zero _, tRUnit_nat (X.pr i)⟩

theorem braid_thread (i : X.ix) (j : Y.ix) :
    Thread (join X Y) (join Y X) (i,j) (j,i) (tBraid X.b Y.b).hom :=
  ⟨by simp [add_comm], tBraid_nat (X.pr i) (Y.pr j)⟩

def cross : Arr S (X.b ⊗ₒ Y.b) (Y.b ⊗ₒ X.b) :=
  twist (join X Y) (fun k => braid (X.d k.1) (Y.d k.2)) ≫ₐ
  atom 1 (tBraid X.b Y.b).hom

theorem cross_graded : Graded (join X Y) (join Y X) (cross (Λ := Λ) X Y) :=
  Graded.seq (graded_twist _ (fun _ => braid_fits _ _))
    (Straight.graded (fun k => ⟨_, braid_thread X Y k.1 k.2⟩))

theorem walk_cross (i : X.ix) (j : Y.ix) :
    Walk (join X Y) (join Y X) (i,j) (j,i)
      (cross (Λ := Λ) X Y) (braid (X.d i) (Y.d j)) (tBraid X.b Y.b).hom := by
  have h := walk_twist (X := join X Y) (i := (i,j))
    (fun k => braid (Λ := Λ) (X.d k.1) (Y.d k.2)) (braid_fits _ _)
  simpa only [cross, mul_one, Mor.aid_seq] using h.seq (braid_thread X Y i j).walk

theorem cross_symm : cross (Λ := Λ) X Y ≫ₐ cross Y X = aid _ := by
  apply ext_left (join X Y)
  rintro ⟨i,j⟩
  rw [((walk_cross X Y i j).seq (walk_cross Y X j i)).left]
  rw [braid_braid, tSymmetry, Mor.seq_aid, Mor.seq_aid]

section Natural

attribute [local simp] add_ten ten_add Mor.add_seq Mor.seq_add

variable {X X' Y Y' Z Z'}
variable {f : Arr (Slots Λ κ) X.b X'.b}
  {g : Arr (Slots Λ κ) Y.b Y'.b} {h : Arr (Slots Λ κ) Z.b Z'.b}

theorem cross_nat (hf : Graded X X' f) (hg : Graded Y Y' g) :
    ten X X' Y Y' f g ≫ₐ cross X' Y' = cross X Y ≫ₐ ten Y Y' X X' g f := by
  induction hf with
  | zero => simp
  | add => simp [*]
  | @atom i i' a e ha he =>
    induction hg with
    | zero => simp
    | add => simp [*]
    | @atom j j' b d hb hd =>
      rw [ten_atom ha hb he hd, ten_atom hb ha hd he,
          (walk_cross X' Y' i' j').after (ha.join hb).right,
          (walk_cross X Y i j).before (hb.join ha).left,
          ← ha.deg, ← hb.deg, he.braid_nat hd, tBraid_nat]

theorem assoc_nat (hf : Graded X X' f) (hg : Graded Y Y' g) (hh : Graded Z Z' h) :
    ten (join X Y) (join X' Y') Z Z' (ten X X' Y Y' f g) h ≫ₐ
      atom 1 (tAssoc X'.b Y'.b Z'.b).hom =
    atom 1 (tAssoc X.b Y.b Z.b).hom ≫ₐ
      ten X X' (join Y Z) (join Y' Z') f (ten Y Y' Z Z' g h) := by
  induction hf with
  | zero => simp
  | add => simp -index only [add_ten, Mor.add_seq, Mor.seq_add, *]
  | atom ha he =>
    induction hg with
    | zero => simp
    | add => simp -index only [add_ten, ten_add, Mor.add_seq, Mor.seq_add, *]
    | atom hb hd =>
      induction hh with
      | zero => simp
      | add => simp -index only [ten_add, Mor.add_seq, Mor.seq_add, *]
      | atom hc hr =>
        rw [ten_atom ha hb he hd, ten_atom hb hc hd hr,
            ten_atom (ha.join hb) hc (he.pair hd) hr,
            ten_atom ha (hb.join hc) he (hd.pair hr),
            atom_seq, atom_seq, one_mul, mul_one,
            join_d, shift_add, map_mul, mul_assoc, tAssoc_nat]

theorem ten_whole (hf : Graded X X' f) {U V : A} (d : Degree κ) (a : Mor U V) :
    ten X X' (whole d U) (whole d V) f (atom 1 a) = Alg.pair f (atom 1 a) := by
  induction hf with
  | zero => simp [Alg.pair]
  | add => simp [*, add_pair]
  | atom hb he => rw [ten_atom hb (whole_cell d a) he one_fits, pair_atom, map_one]

theorem ru_nat (hf : Graded X X' f) :
    ten X X' I I f (atom 1 (aid (tUnit A))) ≫ₐ atom 1 (tRUnit X'.b).hom =
    atom 1 (tRUnit X.b).hom ≫ₐ f := by
  rw [ten_whole hf]
  exact pair_runit f

theorem lu_nat (hf : Graded X X' f) :
    ten I I X X' (atom 1 (aid (tUnit A))) f ≫ₐ atom 1 (tLUnit X'.b).hom =
    atom 1 (tLUnit X.b).hom ≫ₐ f := by
  induction hf with
  | zero => simp
  | add => simp [*]
  | atom ha he =>
    rw [ten_atom (whole_cell 0 _) ha one_fits he, atom_seq, atom_seq,
        one_mul, one_mul, mul_one, tLUnit_nat]
    rw [show (I).d () = 0 from rfl, shift_zero]

end Natural
variable (W : Bar κ A)

local notation "α" X:arg Y:arg Z:arg =>
  atom (1 : S) (IsoA.hom (tAssoc (b X) (b Y) (b Z)))
local notation "ι" X:arg => atom (1 : S) (aid (b X))

theorem triangle :
    α X I Y ≫ₐ ten X X (join I Y) Y (ι X) (atom 1 (tLUnit Y.b).hom) =
    ten (join X I) X Y Y (atom 1 (tRUnit X.b).hom) (ι Y) := by
  rw [ten_straight (straight_id X) (lu_straight Y),
      ten_straight (ru_straight X) (straight_id Y),
      atom_seq, one_mul]
  exact congrArg (atom (1 : S)) (tTriangle X.b Y.b)

theorem pentagon :
    ten (join (join W X) Y) (join W (join X Y)) Z Z (α W X Y) (ι Z) ≫ₐ
      α W (join X Y) Z ≫ₐ
      ten W W (join (join X Y) Z) (join X (join Y Z)) (ι W) (α X Y Z) =
      α (join W X) Y Z ≫ₐ α W X (join Y Z) := by
  rw [ten_straight (assoc_straight W X Y) (straight_id Z),
      ten_straight (straight_id W) (assoc_straight X Y Z)]
  rw [atom_seq, atom_seq, atom_seq, one_mul, one_mul, tPentagon]

theorem hexagon :
    α X Y Z ≫ₐ cross X (join Y Z) ≫ₐ α Y Z X =
    ten (join X Y) (join Y X) Z Z (cross X Y) (ι Z) ≫ₐ α Y X Z ≫ₐ
      ten Y Y (join X Z) (join Z X) (ι Y) (cross X Z) := by
  apply ext_left (join (join X Y) Z)
  rintro ⟨⟨i,j⟩,k⟩
  have L := (assoc_thread X Y Z i j k).walk.seq
    ((walk_cross (Λ := Λ) X (join Y Z) i (j,k)).seq (assoc_thread Y Z X j k i).walk)
  have R := ((walk_cross (Λ := Λ) X Y i j).ten (thread_id Z k).walk).seq
    ((assoc_thread Y X Z j i k).walk.seq ((thread_id Y j).walk.ten (walk_cross X Z i k)))
  rw [L.left, R.left, tHexagon]
  simp [braid_add]

end OAI.Probability.Langlands.Amal.Bar

/-!
# Tensor category of words
-/


namespace OAI.Probability.Langlands.Amal.Words

open Bar Alg
open scoped Ac

variable {Λ κ : Type} {A : Ac.{0}} [Tensor A]

local notation "S" => Slots Λ κ
local notation "C" => Words Λ κ A

instance : Tensor C where
  tObj X Y := lift Λ (join (bar X) (bar Y))
  tMap f g := wrap _ _ _ ((graded f).ten (graded g))
  tMap_aid X Y := ext (ten_id (bar X) (bar Y))
  tMap_seq {X X' X'' Y Y' Y''} f f' g g' :=
    ext (ten_seq (bar X) (bar X') (bar X'') (bar Y) (bar Y') (bar Y'')
      (strip f) (strip f') (strip g) (strip g')).symm
  add_tMap {X X' Y Y'} f f' g :=
    ext (add_ten (bar X) (bar X') (bar Y) (bar Y') (strip f) (strip f') (strip g))
  tMap_add {X X' Y Y'} f g g' :=
    ext (ten_add (bar X) (bar X') (bar Y) (bar Y') (strip f) (strip g) (strip g'))
  tAssoc X Y Z := threadIso _ _ (tAssoc (bar X).b (bar Y).b (bar Z).b)
    (assoc_straight (bar X) (bar Y) (bar Z))
  tAssoc_nat f g h := ext (assoc_nat (graded f) (graded g) (graded h))
  tPentagon W X Y Z := ext (pentagon (bar X) (bar Y) (bar Z) (bar W))

  tBraid X Y :=
    ⟨wrap _ _ _ (cross_graded (bar X) (bar Y)),
     wrap _ _ _ (cross_graded (bar Y) (bar X)),
     ext (cross_symm (bar X) (bar Y)),
     ext (cross_symm (bar Y) (bar X))⟩
  tBraid_nat f g := ext (cross_nat (graded f) (graded g))
  tSymmetry X Y := ext (cross_symm (bar X) (bar Y))
  tHexagon X Y Z := ext (hexagon (bar X) (bar Y) (bar Z))
  tUnit := lift Λ (emp κ A)
  tLUnit X := threadIso _ _ (tLUnit (bar X).b) (lu_straight (bar X))
  tRUnit X := threadIso _ _ (tRUnit (bar X).b) (ru_straight (bar X))
  tLUnit_nat f := ext (lu_nat (graded f))
  tRUnit_nat f := ext (ru_nat (graded f))
  tTriangle X Y := ext (triangle (bar X) (bar Y))

theorem strip_tensor {X X' Y Y' : C} (f : Mor X X') (g : Mor Y Y') :
    strip (f ⊗ₐ g) = ten (bar X) (bar X') (bar Y) (bar Y') (strip f) (strip g) := rfl

/-! ## Coefficients -/

local notation "M" => whole (0 : Degree κ)

theorem collapse (U V : A) :
    Straight (join (M U) (M V)) (M (U ⊗ₒ V)) (aid (U ⊗ₒ V)) := by
  rintro ⟨⟨⟩,⟨⟩⟩
  refine ⟨(), rfl, ?_⟩
  rw [join_pr]
  change aid U ⊗ₐ aid V ≫ₐ aid _ = aid _ ≫ₐ aid _
  simp

theorem cross_whole (U V : A) :
    cross (Λ := Λ) (M U) (M V) = atom 1 (tBraid U V).hom := by
  apply ext_left (join (M U) (M V))
  rintro ⟨⟨⟩,⟨⟩⟩
  rw [(walk_cross (M U) (M V) () ()).left, atom_seq, one_mul,
      show (M V).d () = 0 from rfl, Slots.braid_zero]

theorem base_mul {U U' V V' : A} (a : Mor U U') (b : Mor V V') :
    ten (Λ := Λ) (M U) (M U') (M V) (M V') (atom 1 a) (atom 1 b) ≫ₐ aid _ =
      aid _ ≫ₐ atom 1 (a ⊗ₐ b) := by
  rw [ten_atom (whole_cell _ a) (whole_cell _ b) Slots.one_fits Slots.one_fits]
  simp

theorem base_assoc (U V W : A) :
    ten (Λ := Λ) (join (M U) (M V)) (M (U ⊗ₒ V)) (M W) (M W)
      (atom 1 (aid (U ⊗ₒ V))) (atom 1 (aid W)) ≫ₐ aid _ ≫ₐ atom 1 (tAssoc U V W).hom =
    atom 1 (tAssoc U V W).hom ≫ₐ
      ten (M U) (M U) (join (M V) (M W)) (M (V ⊗ₒ W))
        (atom 1 (aid U)) (atom 1 (aid (V ⊗ₒ W))) ≫ₐ aid _ := by
  rw [ten_straight (collapse U V) (straight_id (M W)),
      ten_straight (straight_id (M U)) (collapse V W),
      tMap_aid, tMap_aid]
  rw [← aid_eq, ← aid_eq]
  simp

@[instance_reducible] def includeBase : TFun A C where
  obj U := lift Λ (M U)
  map a := wrap _ _ (atom 1 a) (.atom (whole_cell 0 a) Slots.one_fits)
  map_aid _ := rfl
  map_seq a b := ext ((coeff S A).map_seq a b)
  map_add a b := ext (atom_add (1 : S) a b)
  mul U V := threadIso _ _ (.refl (U ⊗ₒ V)) (collapse U V)
  mul_nat a b := ext (base_mul a b)
  assoc U V W := ext (base_assoc U V W)
  braid U V := by
    apply ext
    change aid _ ≫ₐ atom (1 : S) (tBraid U V).hom = cross (M U) (M V) ≫ₐ aid _
    rw [Mor.aid_seq, cross_whole, Mor.seq_aid]
  unit := .refl _

  lunit U := by
    apply ext
    change ten (Λ := Λ) (M (tUnit A)) (M (tUnit A)) (M U) (M U) (aid _) (aid _) ≫ₐ
      aid _ ≫ₐ atom 1 (tLUnit U).hom = atom 1 (tLUnit U).hom
    rw [ten_id, Mor.aid_seq, Mor.aid_seq]
  runit U := by
    apply ext
    change ten (Λ := Λ) (M U) (M U) (M (tUnit A)) (M (tUnit A)) (aid _) (aid _) ≫ₐ
      aid _ ≫ₐ atom 1 (tRUnit U).hom = atom 1 (tRUnit U).hom
    rw [ten_id, Mor.aid_seq, Mor.aid_seq]

theorem strip_base {U V : A} (a : Mor U V) :
    strip ((includeBase (Λ := Λ) (κ := κ)).map a) = atom 1 a := rfl

theorem strip_right {X X' : C} {U V : A} (f : Mor X X') (a : Mor U V) :
    strip (f ⊗ₐ includeBase.map a) = Alg.pair (strip f) (atom 1 a) :=
  ten_whole (graded f) 0 a

end OAI.Probability.Langlands.Amal.Words
