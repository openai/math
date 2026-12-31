module

public import OAI.NumberTheory.Langlands.Stored.Active
public import Mathlib.Algebra.Group.Subgroup.Defs
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-!
# Support-free enlargement of passive wires

For active stored arrows between wires:

* `D.freeCat` has as passive arrows *all* support-free arrows. Symmetric monoidal.
* `D.toFree` is the identity-on-wires functor from the original passive category.
* `D.ofFree` interprets in the ambient category; it inherits `Active` and `Stored`
  structures (`D.freeActive`, `D.freeStored`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Stored

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {N C : Ac.{u}} [Tensor N] {S : Store} {F : AF N C} {A : Active F}
variable (D : Stored S A) {X Y Z : N}

/-- Free (= supported in the empty region) arrows form a subgroup. -/
def freeGrp (X Y : N) : AddSubgroup (Mor (F X) (F Y)) where
  carrier := {f | D.Supports ⊥ f}
  zero_mem' := D.supports_zero ⊥ X Y
  add_mem' hf hg := Supports.add hf hg
  neg_mem' hf := Supports.neg hf

/-- The passive category enlarged to all support-free arrows. -/
def freeCat : Ac where
  Carrier := N
  Hom X Y := D.freeGrp X Y
  id X := ⟨aid _, D.supports_aid ⊥ X⟩
  seq f g := ⟨f.val ≫ₐ g.val, Supports.seq f.2 g.2⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.val)
  seq_id f := Subtype.ext (Mor.seq_aid f.val)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.val g.val h.val)
  add_seq f g h := Subtype.ext (Mor.add_seq f.val g.val h.val)
  seq_add f g h := Subtype.ext (Mor.seq_add f.val g.val h.val)
  zero := 0
  id_zero := Subtype.ext (show aid (F 0) = 0 by rw [← F.map_aid, Mor.aid_zero, F.map_zero])
  plus := bip
  fst := ⟨F.map bip.fst, D.supports_passive ⊥ _⟩
  snd := ⟨F.map bip.snd, D.supports_passive ⊥ _⟩
  inl := ⟨F.map bip.inl, D.supports_passive ⊥ _⟩
  inr := ⟨F.map bip.inr, D.supports_passive ⊥ _⟩
  inl_fst _ _ := by
    apply Subtype.ext
    change F.map bip.inl ≫ₐ F.map bip.fst = _
    rw [← F.map_seq, bip.inl_fst, F.map_aid]
  inl_snd _ _ := by
    apply Subtype.ext
    change F.map bip.inl ≫ₐ F.map bip.snd = _
    rw [← F.map_seq, bip.inl_snd, F.map_zero]
    rfl
  inr_fst _ _ := by
    apply Subtype.ext
    change F.map bip.inr ≫ₐ F.map bip.fst = _
    rw [← F.map_seq, bip.inr_fst, F.map_zero]
    rfl
  inr_snd _ _ := by
    apply Subtype.ext
    change F.map bip.inr ≫ₐ F.map bip.snd = _
    rw [← F.map_seq, bip.inr_snd, F.map_aid]
  total _ _ := by
    apply Subtype.ext
    change F.map bip.fst ≫ₐ F.map bip.inl + F.map bip.snd ≫ₐ F.map bip.inr = _
    rw [← F.map_seq, ← F.map_seq, ← F.map_add, bip.total, F.map_aid]

def passive : AF N D.freeCat where
  obj X := X
  map f := ⟨F.map f, D.supports_passive ⊥ _⟩
  map_aid X := Subtype.ext (F.map_aid X)
  map_seq f g := Subtype.ext (F.map_seq f g)
  map_add f g := Subtype.ext (F.map_add f g)

def ofFree : AF D.freeCat C where
  obj X := F X
  map f := (show D.freeGrp _ _ from f).val
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- A free category object as a wire (definitionally identity). -/
def wireOf (P : D.freeCat) : N := P

def valFree {P Q : D.freeCat} (f : Mor P Q) :
    Mor (F (D.wireOf P)) (F (D.wireOf Q)) := D.ofFree.map f

theorem supports_valFree {P Q : D.freeCat} (f : Mor P Q) :
    D.Supports ⊥ (D.valFree f) :=
  (show D.freeGrp _ _ from f).property

theorem faithful_ofFree : D.ofFree.Faithful :=
  fun _ _ _ _ => Subtype.ext

namespace FreeImpl

def tm {P P' Q Q' : D.freeCat} (f : Mor P P') (g : Mor Q Q') :
    Mor (D.passive (D.wireOf P ⊗ₒ D.wireOf Q))
      (D.passive (D.wireOf P' ⊗ₒ D.wireOf Q')) :=
  ⟨A.map (D.valFree f) (D.valFree g), (D.supports_valFree f).map (D.supports_valFree g)⟩

theorem tm_passive (f : Mor X Y) {T} (g : Mor Z T) :
    tm D (D.passive.map f) (D.passive.map g) = D.passive.map (f ⊗ₐ g) :=
  Subtype.ext (A.map_passive f g)

theorem tm_left (f : Mor X Y) (Z : N) :
    tm D (D.passive.map f) (aid (D.passive Z)) = D.passive.map (f ▷ₐ Z) := by
  rw [← AF.map_aid, tm_passive]

theorem tm_right (X : N) (g : Mor Y Z) :
    tm D (aid (D.passive X)) (D.passive.map g) = D.passive.map (X ◁ₐ g) := by
  rw [← AF.map_aid, tm_passive]

theorem tm_aid (P Q : N) :
    tm D (aid (D.passive P)) (aid (D.passive Q)) = aid _ := by
  rw [← AF.map_aid, tm_left, tMap_aid, AF.map_aid]; rfl

theorem tm_add (f f' : Mor (F X) (F Y)) {T} (g : Mor (F Z) (F T)) :
    A.map (f + f') g = A.map f g + A.map f' g := by
  rw [Active.map, A.wr_add, Mor.add_seq]; rfl

theorem tm_add' (f : Mor (F X) (F Y)) {T} (g g' : Mor (F Z) (F T)) :
    A.map f (g + g') = A.map f g + A.map f g' := by
  rw [Active.map, A.wl_add, Mor.seq_add]; rfl

end FreeImpl

open FreeImpl

instance : Tensor D.freeCat where
  tUnit := D.passive (tUnit N)
  tObj P Q := D.passive (D.wireOf P ⊗ₒ D.wireOf Q)
  tMap := tm D
  tAssoc P Q R := D.passive.iso (tAssoc (D.wireOf P) (D.wireOf Q) (D.wireOf R))
  tBraid P Q := D.passive.iso (tBraid (D.wireOf P) (D.wireOf Q))
  tLUnit P := D.passive.iso (tLUnit (D.wireOf P))
  tRUnit P := D.passive.iso (tRUnit (D.wireOf P))
  tMap_aid P Q := tm_aid D (D.wireOf P) (D.wireOf Q)
  tMap_seq f f' g g' := by
    apply Subtype.ext
    exact A.map_seq (D.valFree f) (D.valFree f') (D.valFree g) (D.valFree g')
      ((D.supports_valFree f').commute_all _)
  add_tMap f f' g := Subtype.ext (tm_add (A := A) (D.valFree f) (D.valFree f') (D.valFree g))
  tMap_add f g g' := Subtype.ext (tm_add' (A := A) (D.valFree f) (D.valFree g) (D.valFree g'))
  tAssoc_nat f g h := by
    apply Subtype.ext
    exact A.map_assoc (D.valFree f) (D.valFree g) (D.valFree h)
  tBraid_nat f g := by
    exact Subtype.ext ((D.supports_valFree f).commute_all (D.valFree g)).braid
  tRUnit_nat {P Q} f := by
    apply Subtype.ext
    change A.map (D.valFree f) (aid (F (tUnit N))) ≫ₐ F.map (tRUnit (D.wireOf Q)).hom = _
    rw [A.map_aid, A.wr_unit]; rfl
  tLUnit_nat {P Q} f := by
    apply Subtype.ext
    change A.map (aid (F (tUnit N))) (D.valFree f) ≫ₐ F.map (tLUnit (D.wireOf Q)).hom = _
    rw [A.aid_map, A.wl_unit]; rfl
  tSymmetry P Q := by
    simp only [AF.iso]
    erw [← AF.map_seq, tSymmetry, AF.map_aid]
  tTriangle P Q := by
    simp only [AF.iso]
    erw [tm_right D (D.wireOf P), tm_left D _ (D.wireOf Q), ← AF.map_seq, tTriangle]
    rfl
  tPentagon P Q R T := by
    simp only [AF.iso]
    erw [tm_left D _ (D.wireOf T), tm_right D (D.wireOf P), ← AF.map_seq, ← AF.map_seq,
      ← AF.map_seq, tPentagon]
    rfl
  tHexagon P Q R := by
    simp only [AF.iso]
    erw [tm_left D _ (D.wireOf R), tm_right D (D.wireOf Q), ← AF.map_seq, ← AF.map_seq,
      ← AF.map_seq, ← AF.map_seq, tHexagon]
    rfl

/-- Identity-on-wires passive enlargement to all free arrows. -/
def toFree : TFun N D.freeCat where
  toAF := D.passive
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by apply StrictTFun.mul_nat; exact (tm_passive D f g).symm
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

theorem ofFree_tensor {P P' Q Q' : D.freeCat} (f : Mor P P') (g : Mor Q Q') :
    D.ofFree.map (f ⊗ₐ g) = A.map (D.valFree f) (D.valFree g) := rfl

def freeActive : Active D.ofFree where
  wr {P P'} f Q := A.wr (X := D.wireOf P) (X' := D.wireOf P') f (D.wireOf Q)
  wr_seq {P P' P''} := A.wr_seq (X := D.wireOf P) (X' := D.wireOf P') (X'' := D.wireOf P'')
  wr_add {P P'} := A.wr_add (X := D.wireOf P) (X' := D.wireOf P')
  wr_passive f Q := by
    erw [D.ofFree_tensor, A.map_aid (D.valFree f) (D.wireOf Q)]
    rfl
  wr_natural {P P' Q Q'} f g := by
    erw [D.ofFree_tensor, D.ofFree_tensor, A.aid_map (D.wireOf P'), A.aid_map (D.wireOf P)]
    have h := (D.supports_valFree g).commute_all
      (show Mor (F (D.wireOf P)) (F (D.wireOf P')) from f)
    exact h.symm.eq
  wr_unit {P P'} := A.wr_unit (X := D.wireOf P) (X' := D.wireOf P')
  wr_assoc {P P'} := A.wr_assoc (X := D.wireOf P) (X' := D.wireOf P')

def freeStored : Stored S D.freeActive where
  move := D.move
  move_one := @D.move_one
  move_mul := @D.move_mul
  move_passive m _ _ f := (D.supports_valFree f).fix (by
    intro t ht
    rw [le_bot_iff.mp ht, Store.act_bot, Store.act_bot])
  move_seq := @D.move_seq
  move_add := @D.move_add
  move_wr := @D.move_wr
  exists_tiny' := @D.exists_tiny'
  commute_move := @D.commute_move
  inner' := @D.inner'

def asFree {f : Mor (F X) (F Y)} (hf : D.Supports ⊥ f) : Mor (D.toFree X) (D.toFree Y) :=
  ⟨f, hf⟩

@[simp]
theorem val_asFree {f : Mor (F X) (F Y)} (hf : D.Supports ⊥ f) :
    D.valFree (D.asFree hf) = f := rfl

end OAI.NumberTheory.Langlands.Stored
