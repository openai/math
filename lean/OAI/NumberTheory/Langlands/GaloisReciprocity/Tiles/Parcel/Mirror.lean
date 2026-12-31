module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Spin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Walk
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Mirror iteration

We symmetrize a flag by repeatedly taking the midpoint with its
image under a reindexing of the alphabet. Energy and covariance lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel


variable {A B : Alphabet} {R : Rack}

def duo (g : Perm A) (h : Perm B) : Perm (A.prod B) := Equiv.prodCongr g h

lemma pull_duo (g : Perm A) (h : Perm B) :
    pull (duo g h) = (pull g).prod (pull h) := rfl

lemma rename_one (x : R.Flag A) : rename 1 x = x := R.run_refl _

lemma rename_add (g : Perm A) (x y : R.Flag A) :
    rename g (x+y) = rename g x + rename g y := R.run_add ..

lemma rename_scale (g : Perm A) (x : R.Flag A) (c : ℝ) :
    rename g (x.scale c) = (rename g x).scale c := R.run_scale ..

lemma dist_rename (g : Perm A) (x y : R.Flag A) :
    dist (rename g x) (rename g y) = dist x y := R.dist_run ..

lemma rename_comp (g h : Perm A) (x : R.Flag A) :
    rename g (rename h x) = rename (g.trans h) x :=
  (R.run_trans _ _ _).symm

lemma rename_square {g h i j : Perm A} (eqn : ∀ a, h (g a) = j (i a))
    (x : R.Flag A) :
    rename g (rename h x) = rename i (rename j x) := by
  rw [rename_comp, rename_comp, show g.trans h = i.trans j from Equiv.ext eqn]

def cmid (x y : R.Flag A) := (x+y).scale (1/2)

lemma cmid_eq (x y : R.Flag A) :
    cmid x y = dilate (1/2) (coneAdd x y) := by
  rw [Score2.coneAdd_eq, Score2.dilate_eq]; rfl

lemma dist_cmid (x y z w : R.Flag A) :
    dist (cmid x y) (cmid z w) ≤ (dist x z + dist y w)/2 := by
  rw [cmid_eq, cmid_eq, dist_dilate _ _ (by norm_num)]
  linarith only [dist_coneAdd_le x y z w]

lemma run_cmid (p : Port A B) (x y : R.Flag A) :
    R.run p (cmid x y) = cmid (R.run p x) (R.run p y) := by
  rw [cmid, cmid, R.run_scale, R.run_add]

lemma rename_cmid (g : Perm A) (x y : R.Flag A) :
    rename g (cmid x y) = cmid (rename g x) (rename g y) := run_cmid ..

lemma cmid_self (x : R.Flag A) : cmid x x = x := by
  rw [cmid_eq, coneAdd, interp_self, dilate_dilate _ (by norm_num) (by norm_num)]
  norm_num

variable {n : ℕ}

def mirror (g : Fin n → Perm A) (x : R.Flag A) : Fin (n+1) → R.Flag A :=
  walk x (fun i y => cmid y (rename (g i) y))

@[simp] lemma mirror_zero (g : Fin n → Perm A) (x : R.Flag A) :
    mirror g x 0 = x := rfl

lemma mirror_step (g : Fin n → Perm A) (x : R.Flag A) (i : Fin n) :
    mirror g x i.succ = cmid (mirror g x i.castSucc) (rename (g i) (mirror g x i.castSucc)) :=
  rfl

def scar (g : Fin n → Perm A) (x : R.Flag A) (i : Fin n) : ℝ :=
  dist (mirror g x i.castSucc) (rename (g i) (mirror g x i.castSucc))

lemma scars (g : Fin n → Perm A) (x y : R.Flag A) (fixed : ∀ i, rename (g i) y = y) :
    ∑ i, scar g x i ^ 2 ≤ 4 * dist x y ^ 2 := by
  refine reflection_losses (mirror g x) _ y ?_ ?_
  · intro i; conv => lhs; rw [← fixed i, dist_rename]
  · intro i; rw [mirror_step, cmid_eq]

lemma test_mirror (g : Fin n → Perm A) (x : R.Flag A)
    (y : R.Flag B) (s : Shift B A) (j : Fin (n+1))
    (comm : ∀ i : Fin n, i.castSucc < j → ∀ b a, g i (s b a) = s b (g i a)) :
    test y s x ≤ test y s (mirror g x j) := by
  refine up_to (fun j => _ ≤ test y s (mirror g x j)) le_rfl _ ?_
  intro i lt ih
  refine ih.trans ?_
  rw [mirror_step, cmid_eq, Score2.coneAdd_eq, test_dilate _ _ _ (by norm_num)]
  have h := test_super y s (mirror g x i.castSucc) (rename (g i) (mirror g x i.castSucc))
  rw [test_rename _ _ _ _ (comm i lt)] at h; linarith only [h]

variable {S : Static} (X : Screen S)

lemma rename_adjoin (g : Perm A) (h : Perm B) (x : X.Flag A) (y : S.Flag B) :
    rename (duo g h) (X.adjoin x y) = X.adjoin (rename g x) (rename h y) :=
  X.run_prod_adjoin x y (pull g) (pull h)

lemma cmid_adjoin (x z : X.Flag A) (y : S.Flag B) :
    X.adjoin (cmid x z) y = cmid (X.adjoin x y) (X.adjoin z y) := by
  conv => lhs; rw [← cmid_self y]
  unfold cmid
  rw [X.adjoin_scale, X.adjoin_add]

lemma mirror_adjoin_step (g : Fin n → Perm A) (x : X.Flag A)
    (y : S.Flag B) (i : Fin n) :
    X.adjoin (mirror g x i.succ) y =
      cmid (X.adjoin (mirror g x i.castSucc) y)
        (rename (duo (g i) 1) (X.adjoin (mirror g x i.castSucc) y)) := by
  rw [rename_adjoin, rename_one, mirror_step, cmid_adjoin]

lemma scar_transport (g : Fin n → Perm A) (x : X.Flag A) (i : Fin n)
    (y : S.Flag B) (e swap : Perm (A.prod B))
    (fixed : rename swap (X.adjoin x y) = X.adjoin x y)
    (comm : ∀ j, j < i → ∀ w, duo (g j) 1 (swap w) = swap (duo (g j) 1 w))
    (transfer : ∀ w, duo (g i) 1 (swap w) = swap (e w)) :
    dist (X.adjoin (mirror g x i.castSucc) y)
      (rename e (X.adjoin (mirror g x i.castSucc) y)) = scar g x i := by
  have h : rename swap (X.adjoin (mirror g x i.castSucc) y) =
      X.adjoin (mirror g x i.castSucc) y := by
    refine up_to (fun k => rename swap (X.adjoin (mirror g x k) y) =
      X.adjoin (mirror g x k) y) fixed _ ?_
    intro j lt ih
    rw [mirror_adjoin_step, rename_cmid, rename_square (comm j lt), ih]
  rw [← h, ← rename_square transfer, dist_rename, rename_adjoin,
    rename_one, X.dist_adjoin_left]; rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
