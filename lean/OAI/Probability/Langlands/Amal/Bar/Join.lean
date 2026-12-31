module

public import OAI.Probability.Langlands.Amal.Words
public import OAI.Probability.Langlands.Amal.Block
public import OAI.Probability.Langlands.Amal.Alg.Zip
public import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tracking a strand through an operator

For coherence verifications.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal.Bar

open Alg
open scoped Ac

variable {Λ κ : Type} {A : Ac.{0}} {X Y Z : Bar κ A}

local notation "S" => Slots Λ κ

structure Walk (X Y : Bar κ A) (i : X.ix) (j : Y.ix) (f : Arr S X.b Y.b)
    (e : S) (a : Mor X.b Y.b) : Prop extends Thread X Y i j a where
  fits : e.Fits (X.d i)
  left : atom 1 (X.pr i) ≫ₐ f = atom e (X.pr i ≫ₐ a)
  right : f ≫ₐ atom 1 (Y.pr j) = atom e (a ≫ₐ Y.pr j)

variable {i : X.ix} {j : Y.ix} {k : Z.ix} {a : Mor X.b Y.b} {b : Mor Y.b Z.b}
  {f : Arr (Slots Λ κ) X.b Y.b} {g : Arr (Slots Λ κ) Y.b Z.b} {e d : Slots Λ κ}

theorem Thread.walk (h : Thread X Y i j a) : Walk X Y i j (atom (1 : S) a) 1 a :=
  ⟨h, Slots.one_fits, by simp, by simp⟩

theorem Walk.after {U : A} (h : Walk X Y i j f e a)
    {c : Mor U X.b} (hc : c ≫ₐ X.pr i = c) (r : S) :
    atom r c ≫ₐ f = atom (r * e) (c ≫ₐ a) := by
  have H : atom r c ≫ₐ atom 1 (X.pr i) = atom r c := by simp [hc]
  rw [← H, Mor.seq_assoc, h.left, atom_seq, ← Mor.seq_assoc, hc]

theorem Walk.before {U : A} (h : Walk X Y i j f e a)
    {c : Mor Y.b U} (hc : Y.pr j ≫ₐ c = c) (r : S) :
    f ≫ₐ atom r c = atom (e * r) (a ≫ₐ c) := by
  have H : atom 1 (Y.pr j) ≫ₐ atom r c = atom r c := by simp [hc]
  rw [← H, ← Mor.seq_assoc, h.right, atom_seq, Mor.seq_assoc, hc]

theorem Walk.seq (h : Walk X Y i j f e a) (h' : Walk Y Z j k g d b) :
    Walk X Z i k (f ≫ₐ g) (e*d) (a ≫ₐ b) := by
  refine ⟨h.toThread.seq h'.toThread, h.fits.mul ?_, ?_, ?_⟩
  · rw [h.deg]; exact h'.fits
  · rw [← Mor.seq_assoc, h.left, h'.after h.toThread.cell.right, Mor.seq_assoc]
  · rw [Mor.seq_assoc, h'.right, h.before, Mor.seq_assoc]
    rw [← h'.commute, ← Mor.seq_assoc, diag]

def twist (X : Bar κ A) (r : X.ix → S) : Arr S X.b X.b :=
  ∑ i, atom (r i) (X.pr i)

theorem twist_left {U : A} (r : X.ix → S) {c : Mor U X.b}
    (hc : c ≫ₐ X.pr i = c) (e : S) :
    atom e c ≫ₐ twist X r = atom (e * r i) c := by
  rw [twist, Mor.seq_sum, Finset.sum_eq_single i]
  · simp [hc]
  · intro j _ hj
    rw [atom_seq, ← hc, Mor.seq_assoc, X.off (Ne.symm hj), Mor.seq_zero, atom_zero]
  · simp

theorem twist_right {U : A} (r : X.ix → S) {c : Mor X.b U}
    (hc : X.pr i ≫ₐ c = c) (e : S) :
    twist X r ≫ₐ atom e c = atom (r i * e) c := by
  rw [twist, Mor.sum_seq, Finset.sum_eq_single i]
  · simp [hc]
  · intro j _ hj
    rw [atom_seq, ← hc, ← Mor.seq_assoc, X.off hj, Mor.zero_seq, atom_zero]
  · simp

theorem walk_twist (r : X.ix → S) (hr : (r i).Fits (X.d i)) :
    Walk X X i i (twist X r) (r i) (aid X.b) :=
  ⟨thread_id X i, hr,
    by rw [twist_left r (X.diag i)]; simp,
    by rw [twist_right r (X.diag i)]; simp⟩

theorem graded_twist (r : X.ix → S) (hr : ∀ i, (r i).Fits (X.d i)) :
    Graded X X (twist X r) :=
  graded_sum fun i => Graded.atom (pr_cell X i) (hr i)

theorem twist_cancel (r s : X.ix → S) (h : ∀ i, r i * s i = 1) :
    twist X r ≫ₐ twist X s = aid _ :=
  ext_left X fun i => by
    rw [← Mor.seq_assoc, twist_left r (X.diag i), twist_left s (X.diag i), one_mul, h]
    simp

def twistIso (X : Bar κ A) (r : X.ix → Sˣ) : IsoA (obj S X.b) (obj S X.b) :=
  ⟨twist X (fun i => (r i).val), twist X (fun i => (r i)⁻¹.val),
   twist_cancel _ _ (fun i => (r i).val_inv), twist_cancel _ _ (fun i => (r i).inv_val)⟩

end OAI.Probability.Langlands.Amal.Bar

/-!
# Tensoring graded arrows

Labels juxtaposed on adjacent blocks. Realized by packing interleaved
slots into blocks by a permutation, depending only on the degrees.
-/


namespace OAI.Probability.Langlands.Amal.Bar

open CategoryTheory.Langlands

open Alg Slots
open scoped Ac

variable {Λ κ : Type} {A : Ac.{0}} [Tensor A]

local notation "S" => Slots Λ κ

abbrev join (X Y : Bar κ A) : Bar κ A where
  b := X.b ⊗ₒ Y.b
  parts := .times X.parts Y.parts
  d k := X.d k.1 + Y.d k.2
  pr k := X.pr k.1 ⊗ₐ Y.pr k.2
  diag k := by simp [tMap_seq_tMap]
  off := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    rw [tMap_seq_tMap]
    by_cases hi : i=i'
    · rw [Y.off (show j ≠ j' from fun hj => h (Prod.ext hi hj)), tMap_zero]
    · rw [X.off hi, zero_tMap]
  total := by
    change (∑ k : X.ix × Y.ix, X.pr k.1 ⊗ₐ Y.pr k.2) = _
    simp [Fintype.sum_prod_type, ← tMap_sum, ← sum_tMap, total]

variable (X X' X'' Y Y' Y'' : Bar κ A)

@[simp] theorem join_d (i : X.ix) (j : Y.ix) :
    (join X Y).d (i,j) = X.d i + Y.d j := rfl

@[simp] theorem join_pr (i : X.ix) (j : Y.ix) :
    (join X Y).pr (i,j) = X.pr i ⊗ₐ Y.pr j := rfl

def packIso : IsoA (obj S (X.b ⊗ₒ Y.b)) (obj S (X.b ⊗ₒ Y.b)) :=
  twistIso (join X Y) (fun k => pack (X.d k.1) (Y.d k.2))

def ten (f : Arr S X.b X'.b) (g : Arr S Y.b Y'.b) :
    Arr S (X.b ⊗ₒ Y.b) (X'.b ⊗ₒ Y'.b) :=
  (packIso X Y).inv ≫ₐ zip f g ≫ₐ (packIso X' Y').hom

theorem ten_seq (f : Arr S X.b X'.b) (f' : Arr S X'.b X''.b)
    (g : Arr S Y.b Y'.b) (g' : Arr S Y'.b Y''.b) :
    ten X X' Y Y' f g ≫ₐ ten X' X'' Y' Y'' f' g' =
    ten X X'' Y Y'' (f ≫ₐ f') (g ≫ₐ g') := by
  simp [ten, zip_seq]

theorem ten_id : ten (Λ := Λ) X X Y Y (aid _) (aid _) = aid _ := by simp [ten]

theorem add_ten (f f' : Arr S X.b X'.b) (g : Arr S Y.b Y'.b) :
    ten X X' Y Y' (f+f') g = ten X X' Y Y' f g + ten X X' Y Y' f' g := by
  simp [ten, add_zip, Mor.add_seq, Mor.seq_add]

theorem ten_add (f : Arr S X.b X'.b) (g g' : Arr S Y.b Y'.b) :
    ten X X' Y Y' f (g+g') = ten X X' Y Y' f g + ten X X' Y Y' f g' := by
  simp [ten, zip_add, Mor.add_seq, Mor.seq_add]

@[simp] theorem zero_ten (g : Arr S Y.b Y'.b) : ten X X' Y Y' 0 g = 0 := by
  simpa using (add_ten X X' Y Y' 0 0 g).symm

@[simp] theorem ten_zero (f : Arr S X.b X'.b) : ten X X' Y Y' f 0 = 0 := by
  simpa using (ten_add X X' Y Y' f 0 0).symm

variable {X X' Y Y'}
variable {i : X.ix} {i' : X'.ix} {j : Y.ix} {j' : Y'.ix}
  {a : Mor X.b X'.b} {b : Mor Y.b Y'.b}

theorem Cell.join (ha : Cell X X' i i' a) (hb : Cell Y Y' j j' b) :
    Cell (join X Y) (join X' Y') (i,j) (i',j') (a ⊗ₐ b) :=
  ⟨by simp [ha.deg, hb.deg],
   by simp [tMap_seq_tMap, ha.left, hb.left],
   by simp [tMap_seq_tMap, ha.right, hb.right]⟩

theorem Thread.join (ha : Thread X X' i i' a) (hb : Thread Y Y' j j' b) :
    Thread (join X Y) (join X' Y') (i,j) (i',j') (a ⊗ₐ b) :=
  ⟨by simp [ha.deg, hb.deg], by simp [tMap_seq_tMap, ha.commute, hb.commute]⟩

variable {e d : Slots Λ κ}

theorem ten_atom (ha : Cell X X' i i' a) (hb : Cell Y Y' j j' b)
    (he : e.Fits (X.d i)) (hd : d.Fits (Y.d j)) :
    ten X X' Y Y' (atom e a) (atom d b) = atom (e * shift (X.d i) d) (a ⊗ₐ b) := by
  let r (U V : Bar κ A) (k : (join U V).ix) : S := (pack (U.d k.1) (V.d k.2)).val
  have h : atom (ev e * od d) (a ⊗ₐ b) ≫ₐ (packIso X' Y').hom =
      (packIso X Y).hom ≫ₐ atom (e * shift (X.d i) d) (a ⊗ₐ b) := by
    change _ ≫ₐ twist _ (r X' Y') = twist _ (r X Y) ≫ₐ _
    rw [twist_left (X := join X' Y') _ (ha.join hb).right, twist_right (X := join X Y) _ (ha.join hb).left]
    simp only [r, ← ha.deg, ← hb.deg]
    rw [pack_spec he hd]
  rw [ten, zip_atom, h, IsoA.inv_hom_seq]
variable {f : Arr (Slots Λ κ) X.b X'.b} {g : Arr (Slots Λ κ) Y.b Y'.b}

theorem Graded.ten (hf : Graded X X' f) (hg : Graded Y Y' g) :
    Graded (join X Y) (join X' Y') (ten X X' Y Y' f g) := by
  induction hf with
  | zero => rw [zero_ten]; exact .zero
  | add _ _ h k => rw [add_ten]; exact .add h k
  | atom ha he =>
    induction hg with
    | zero => rw [ten_zero]; exact .zero
    | add _ _ h k => rw [ten_add]; exact .add h k
    | atom hb hd =>
      rw [ten_atom ha hb he hd]
      exact .atom (ha.join hb) (he.pair hd)

theorem ten_pr (X Y : Bar κ A) (i : X.ix) (j : Y.ix) :
    ten X X Y Y (atom (1 : S) (X.pr i)) (atom 1 (Y.pr j)) =
    atom 1 ((join X Y).pr (i,j)) := by
  rw [ten_atom (pr_cell X i) (pr_cell Y j) one_fits one_fits, map_one, one_mul]

theorem Walk.ten (ha : Walk X X' i i' f e a) (hb : Walk Y Y' j j' g d b) :
    Walk (join X Y) (join X' Y') (i,j) (i',j')
      (ten X X' Y Y' f g) (e * shift (X.d i) d) (a ⊗ₐ b) := by
  refine ⟨ha.toThread.join hb.toThread, ha.fits.pair hb.fits, ?_, ?_⟩
  · rw [← ten_pr, ten_seq, ha.left, hb.left,
        ten_atom ha.toThread.cell hb.toThread.cell ha.fits hb.fits, join_pr, tMap_seq_tMap]

  · rw [← ten_pr, ten_seq, ha.right, hb.right, join_pr, tMap_seq_tMap,
        ← ha.commute, ← hb.commute, ten_atom ha.toThread.cell hb.toThread.cell ha.fits hb.fits]

theorem ten_straight (ha : Straight X X' a) (hb : Straight Y Y' b) :
    ten X X' Y Y' (atom (1 : S) a) (atom 1 b) = atom 1 (a ⊗ₐ b) := by
  apply ext_left (join X Y)
  rintro ⟨i,j⟩
  obtain ⟨i',hi⟩ := ha i
  obtain ⟨j',hj⟩ := hb j
  rw [(hi.walk.ten hj.walk).left, atom_seq, map_one]

end OAI.Probability.Langlands.Amal.Bar
