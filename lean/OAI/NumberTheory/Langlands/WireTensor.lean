module

public import OAI.NumberTheory.Langlands.Wires
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Tensor structure on Wires

`f.Tracks t` means represented by the matrix of the family of functions `t`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Matrix Kronecker Classical Mor
open scoped Ac

open WeightMonodromy.Thread

variable {X Y Z W : Wires}

def Mor.Tracks (f : Mor X Y) (t : ∀ n, X.Raw n → Y.Raw n) : Prop :=
  f.Writes (fun n => wire ℤ (t n))

namespace Mor.Tracks

variable {f : Mor X Y} {t : ∀ n, X.Raw n → Y.Raw n}

lemma writes (h : f.Tracks t) : f.Writes (fun n => wire ℤ (t n)) := h

lemma aid (X : Wires) : (aid X).Tracks (fun _ => id) :=
  (Writes.aid X).congr (Eventually.of_forall fun _ => wire_id.symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma seq (h : f.Tracks t) {g : Mor Y Z} {s} (k : g.Tracks s) :
    (f ≫ₐ g).Tracks (fun n => s n ∘ t n) :=
  (h.writes.seq k.writes).congr (Eventually.of_forall fun _ => wire_mul_wire ..)

lemma congr (h : f.Tracks t) {s : ∀ n, X.Raw n → Y.Raw n}
    (k : ∀ᶠ n in u.f, t n = s n) : f.Tracks s :=
  h.writes.congr (k.mono fun _ => congrArg (wire ℤ))

lemma eq (h : f.Tracks t) {g : Mor X Y} {s} (k : g.Tracks s)
    (e : ∀ᶠ n in u.f, t n = s n) : f = g :=
  h.writes.eq k.writes (e.mono fun _ => congrArg (wire ℤ))

lemma eq_refl (h : f.Tracks t) {g : Mor X Y} (k : g.Tracks t) : f = g :=
  h.eq k (Eventually.of_forall fun _ => rfl)

end Mor.Tracks

namespace WeightMonodromy.Thread

def ofInjection (X Y : Wires) (t : ∀ n, X.Raw n → Y.Raw n)
    (ht : ∀ᶠ n in u.f, Function.Injective (t n)) : Mor X Y :=
  ofThin X Y (fun n => wire ℤ (t n)) (.atom (ht.mono fun _ h => Partial.of_injective h))

lemma tracksInjection (X Y : Wires) (t : ∀ n, X.Raw n → Y.Raw n)
    (ht : ∀ᶠ n in u.f, Function.Injective (t n)) : (ofInjection X Y t ht).Tracks t :=
  writes_ofThin ..

/-- Inverse permutations give isomorphisms. -/
def ofPerm (X Y : Wires) (t : ∀ n, X.Raw n → Y.Raw n) (s : ∀ n, Y.Raw n → X.Raw n)
    (h : ∀ᶠ n in u.f, Function.LeftInverse (s n) (t n))
    (k : ∀ᶠ n in u.f, Function.LeftInverse (t n) (s n)) : IsoA X Y :=
  let e := tracksInjection X Y t (h.mono fun _ h => h.injective)
  let d := tracksInjection Y X s (k.mono fun _ h => h.injective)
  ⟨_, _, (e.seq d).eq (.aid _) (h.mono fun _ h => funext h),
    (d.seq e).eq (.aid _) (k.mono fun _ h => funext h)⟩

lemma tracksPerm (X Y : Wires) (t s h k) : (ofPerm X Y t s h k).hom.Tracks t :=
  rfl

lemma tracksPerm_inv (X Y : Wires) (t s h k) : (ofPerm X Y t s h k).inv.Tracks s :=
  rfl

def ofEquiv (X Y : Wires) (t : ∀ n, X.Raw n ≃ Y.Raw n) : IsoA X Y :=
  ofPerm X Y (fun n => t n) (fun n => (t n).symm)
    (Eventually.of_forall fun _ => Equiv.symm_apply_apply _)
    (Eventually.of_forall fun _ => Equiv.apply_symm_apply _)

lemma tracksEquiv (X Y : Wires) (t) : (ofEquiv X Y t).hom.Tracks (fun n => t n) :=
  tracksPerm ..

lemma tracksEquiv_inv (X Y : Wires) (t) :
    (ofEquiv X Y t).inv.Tracks (fun n => (t n).symm) :=
  tracksPerm_inv ..

namespace Pre

def unit : Wires := Col.unit
@[implicit_reducible] def mul (X Y : Wires) : Wires := Col.mul X Y

def kron (f : Mor X Y) (g : Mor Z W) : Mor (mul X Z) (mul Y W) :=
  Col.Arr.kron f g

end Pre
end WeightMonodromy.Thread

open Pre

lemma Mor.Writes.kron {f : Mor X Y} {g : Mor Z W} {F G} (hf : f.Writes F) (hg : g.Writes G) :
    (kron f g).Writes (fun n => F n ⊗ₖ G n) :=
  Col.Arr.Rep.kron hf hg

lemma Mor.Tracks.kron {f : Mor X Y} {g : Mor Z W} {t s}
    (hf : f.Tracks t) (hg : g.Tracks s) :
    (kron f g).Tracks (fun n => Prod.map (t n) (s n)) :=
  (hf.writes.kron hg.writes).congr (Eventually.of_forall fun _ => wire_kron_wire ..)

namespace WeightMonodromy.Thread.Pre

def alpha (X Y Z : Wires) : IsoA (mul (mul X Y) Z) (mul X (mul Y Z)) :=
  ofEquiv _ _ (fun n => Equiv.prodAssoc (X.Raw n) (Y.Raw n) (Z.Raw n))

lemma tr_alpha (X Y Z : Wires) :
    (alpha X Y Z).hom.Tracks (fun n => Equiv.prodAssoc (X.Raw n) (Y.Raw n) (Z.Raw n)) :=
  tracksEquiv ..

def braid (X Y : Wires) : IsoA (mul X Y) (mul Y X) :=
  ofEquiv _ _ (fun n => Equiv.prodComm (X.Raw n) (Y.Raw n))

lemma tr_braid (X Y : Wires) :
    (braid X Y).hom.Tracks (fun n => Equiv.prodComm (X.Raw n) (Y.Raw n)) :=
  tracksEquiv ..

def left (X : Wires) : IsoA (mul unit X) X :=
  ofEquiv _ _ (fun n => Equiv.punitProd (X.Raw n))

lemma tr_left (X : Wires) :
    (left X).hom.Tracks (fun n => Equiv.punitProd (X.Raw n)) :=
  tracksEquiv ..

def right (X : Wires) : IsoA (mul X unit) X :=
  ofEquiv _ _ (fun n => Equiv.prodPUnit (X.Raw n))

lemma tr_right (X : Wires) :
    (right X).hom.Tracks (fun n => Equiv.prodPUnit (X.Raw n)) :=
  tracksEquiv ..

set_option backward.isDefEq.respectTransparency.types false in
lemma square {f : Mor X Y} {g : Mor Z W} {l : Mor X Z} {r : Mor Y W}
    {e : ∀ n, X.Raw n ≃ Z.Raw n} {d : ∀ n, Y.Raw n ≃ W.Raw n}
    {F G} (hf : f.Writes F) (hg : g.Writes G)
    (hl : l.Tracks (fun n => e n)) (hr : r.Tracks (fun n => d n))
    (h : ∀ n y x, F n y x = G n (d n y) (e n x)) :
    f ≫ₐ r = l ≫ₐ g :=
  (hf.seq hr.writes).eq_of (hl.writes.seq hg) fun n => by
    ext
    rw [wire_mul_apply, mul_wire_apply, h, Equiv.apply_symm_apply]

variable {X' Y' Z' : Wires}

lemma alpha_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    kron (kron f g) h ≫ₐ (alpha ..).hom = (alpha ..).hom ≫ₐ kron f (kron g h) :=
  square (((Writes.rep f).kron (.rep g)).kron (.rep h))
    ((Writes.rep f).kron ((Writes.rep g).kron (.rep h)))
    (tr_alpha ..) (tr_alpha ..) (fun _ _ _ => mul_assoc ..)

lemma braid_nat (f : Mor X X') (g : Mor Y Y') :
    kron f g ≫ₐ (braid ..).hom = (braid ..).hom ≫ₐ kron g f :=
  square ((Writes.rep f).kron (.rep g)) ((Writes.rep g).kron (.rep f))
    (tr_braid ..) (tr_braid ..) (fun _ _ _ => mul_comm ..)

lemma wr_unit : (aid unit).Writes (fun _ => of fun _ _ => 1) :=
  (Writes.aid unit).congr (Eventually.of_forall fun n => Matrix.ext fun i j => by
    rw [one_apply, ite_eq_left (show i = j from Subsingleton.elim (α := Unit) _ _)]
    rfl)

lemma left_nat (f : Mor X X') :
    kron (aid unit) f ≫ₐ (left ..).hom = (left ..).hom ≫ₐ f :=
  square (wr_unit.kron (.rep f)) (.rep f) (tr_left ..) (tr_left ..)
    (fun _ _ _ => one_mul ..)

lemma right_nat (f : Mor X X') :
    kron f (aid unit) ≫ₐ (right ..).hom = (right ..).hom ≫ₐ f :=
  square ((Writes.rep f).kron wr_unit) (.rep f) (tr_right ..) (tr_right ..)
    (fun _ _ _ => mul_one ..)

lemma pentagon (W X Y Z : Wires) :
    kron (alpha W X Y).hom (aid Z) ≫ₐ (alpha W (mul X Y) Z).hom ≫ₐ
      kron (aid W) (alpha X Y Z).hom =
    (alpha (mul W X) Y Z).hom ≫ₐ (alpha W X (mul Y Z)).hom :=
  (((tr_alpha W X Y).kron (.aid Z)).seq
    ((tr_alpha ..).seq ((Tracks.aid W).kron (tr_alpha X Y Z)))).eq_refl
    ((tr_alpha ..).seq (tr_alpha ..))

lemma hex (X Y Z : Wires) :
    (alpha X Y Z).hom ≫ₐ (braid X (mul Y Z)).hom ≫ₐ (alpha Y Z X).hom =
    kron (braid X Y).hom (aid Z) ≫ₐ (alpha Y X Z).hom ≫ₐ kron (aid Y) (braid X Z).hom :=
  ((tr_alpha X Y Z).seq ((tr_braid ..).seq (tr_alpha ..))).eq_refl
    (((tr_braid X Y).kron (.aid Z)).seq
      ((tr_alpha ..).seq ((Tracks.aid Y).kron (tr_braid X Z))))

set_option backward.isDefEq.respectTransparency.types false in
open Mor.Writes in
@[implicit_reducible]
instance : SemTensor Wires where
  tObj := mul
  tMap := kron
  tMap_aid X Y := ((Tracks.aid X).kron (.aid Y)).eq_refl (.aid _)
  tMap_seq f f' g g' :=
    (((rep f).seq (rep f')).kron ((rep g).seq (rep g'))).eq_of
      (((rep f).kron (rep g)).seq ((rep f').kron (rep g')))
      (fun _ => Matrix.mul_kronecker_mul ..)
  add_tMap f f' g := (((rep f).add (rep f')).kron (rep g)).eq_of
    (((rep f).kron (rep g)).add ((rep f').kron (rep g)))
    (fun _ => Matrix.add_kronecker ..)
  tMap_add f g g' := ((rep f).kron ((rep g).add (rep g'))).eq_of
    (((rep f).kron (rep g)).add ((rep f).kron (rep g')))
    (fun _ => Matrix.kronecker_add ..)
  tAssoc := alpha
  tAssoc_nat := alpha_nat
  tPentagon := pentagon
  tBraid := braid
  tBraid_nat := braid_nat
  tSymmetry X Y := ((tr_braid X Y).seq (tr_braid ..)).eq_refl (.aid _)
  tHexagon := hex

instance : Tensor Wires where
  tUnit := unit
  tLUnit := left
  tRUnit := right
  tLUnit_nat := left_nat
  tRUnit_nat := right_nat
  tTriangle X Y := ((tr_alpha X unit Y).seq ((Tracks.aid X).kron (tr_left Y))).eq_refl
    ((tr_right X).kron (.aid Y))

end WeightMonodromy.Thread.Pre

theorem Raw_tensor (X Y : Wires) (n : ℕ) :
    (X ⊗ₒ Y).Raw n = (X.Raw n × Y.Raw n) := rfl

theorem Raw_unit (n : ℕ) : (tUnit Wires).Raw n = Unit := rfl

lemma Mor.Writes.tensor {f : Mor X Y} {g : Mor Z W} {F G}
    (hf : f.Writes F) (hg : g.Writes G) :
    (f ⊗ₐ g).Writes (fun n => F n ⊗ₖ G n) := hf.kron hg

namespace Mor.Tracks

lemma tensor {f : Mor X Y} {g : Mor Z W} {t s}
    (hf : f.Tracks t) (hg : g.Tracks s) :
    (f ⊗ₐ g).Tracks (fun n => Prod.map (t n) (s n)) := hf.kron hg

lemma tAssoc (X Y Z : Wires) :
    (tAssoc X Y Z).hom.Tracks (fun n => Equiv.prodAssoc (X.Raw n) (Y.Raw n) (Z.Raw n)) := rfl

lemma tAssoc_inv (X Y Z : Wires) :
    (SemTensor.tAssoc X Y Z).inv.Tracks (fun n => (Equiv.prodAssoc (X.Raw n) (Y.Raw n) (Z.Raw n)).symm) := rfl

lemma tBraid (X Y : Wires) :
    (tBraid X Y).hom.Tracks (fun n => Equiv.prodComm (X.Raw n) (Y.Raw n)) := rfl

lemma tBraid_inv (X Y : Wires) :
    (SemTensor.tBraid X Y).inv.Tracks (fun n => (Equiv.prodComm (X.Raw n) (Y.Raw n)).symm) := rfl

lemma tLUnit (X : Wires) :
    (tLUnit X).hom.Tracks (fun n => Equiv.punitProd (X.Raw n)) := rfl

lemma tLUnit_inv (X : Wires) :
    (Tensor.tLUnit X).inv.Tracks (fun n => (Equiv.punitProd (X.Raw n)).symm) := rfl

lemma tRUnit (X : Wires) :
    (tRUnit X).hom.Tracks (fun n => Equiv.prodPUnit (X.Raw n)) := rfl

lemma tRUnit_inv (X : Wires) :
    (Tensor.tRUnit X).inv.Tracks (fun n => (Equiv.prodPUnit (X.Raw n)).symm) := rfl

end Mor.Tracks
end OAI.NumberTheory.Langlands
