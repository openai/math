module

public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Clipped operators

In a lattice of flags, images under an operator only make sense up to a
low clipping level (dually for preimages); without that convention they
needn't be flags. This file abstracts the resulting operations on a
ranked lattice, for P2 `fc:localu:U2`. We axiomatize the adjunction by equality
of gaps in a clipping window. The resulting operators form a monoid. They
restrict to any interval and are especially easy to pass through limits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

/-- Operator by image/preimage, with clipping. -/
structure Clip (L : Type*) [Lattice L] [Ranked L] where
  /-- `img x a` is the image of `x` joined with `a`. -/
  img : L → L → L
  /-- `pre x b` is the preimage of `x` met with `b`. -/
  pre : L → L → L
  le_img (x a) : a ≤ img x a
  img_le (x a) : img x a ≤ x ⊔ a
  pre_le (x b) : pre x b ≤ b
  le_pre (x b) : x ⊓ b ≤ pre x b
  adj ⦃x y a b⦄ : a ≤ y → x ≤ b → a ≤ b → gap (img x a) y = gap x (pre y b)

namespace Clip

variable {L : Type*} [Lattice L] [Ranked L] (F G : Clip L) {x x' y y' a b : L}

theorem gap_img (ha : a ≤ y) (hb : x ≤ b) :
    gap (F.img x a) y = gap x (F.pre y b) := by
  rw [F.adj ha (hb.trans le_sup_left) le_sup_right]
  have h : b ⊓ a ≤ y := inf_le_right.trans ha
  rw [← F.adj h (hb.trans le_sup_left) (inf_le_left.trans le_sup_left), F.adj h hb inf_le_left]

theorem gc (ha : a ≤ y) (hb : x ≤ b) :
    F.img x a ≤ y ↔ x ≤ F.pre y b := by
  rw [← gap_eq_zero, F.gap_img ha hb, gap_eq_zero]

theorem img_mono (h : x ≤ x') (k : y ≤ y') : F.img x y ≤ F.img x' y' := by
  rw [F.gc (k.trans (F.le_img _ _)) h]
  exact h.trans <| (F.gc (F.le_img _ _) le_rfl).mp le_rfl

theorem pre_mono (h : x ≤ x') (k : y ≤ y') : F.pre x y ≤ F.pre x' y' := by
  rw [← F.gc h ((F.pre_le _ _).trans k)]
  exact le_trans ((F.gc le_rfl (F.pre_le _ _)).mpr le_rfl) h

theorem img_sup (x x' y y') :
    F.img (x ⊔ x') (y ⊔ y') = F.img x y ⊔ F.img x' y' := by
  apply le_antisymm _ (sup_le (F.img_mono le_sup_left le_sup_left)
      (F.img_mono le_sup_right le_sup_right))
  have h := (F.le_img x y).trans (le_sup_left (b := F.img x' y'))
  have h' := (F.le_img x' y').trans (le_sup_right (a := F.img x y))
  rw [F.gc (sup_le h h') le_rfl]
  exact sup_le ((F.gc h le_sup_left).mp le_sup_left)
    ((F.gc h' le_sup_right).mp le_sup_right)

theorem pre_inf (x x' y y') :
    F.pre (x ⊓ x') (y ⊓ y') = F.pre x y ⊓ F.pre x' y' := by
  apply le_antisymm (le_inf (F.pre_mono inf_le_left inf_le_left)
      (F.pre_mono inf_le_right inf_le_right))
  have h := (inf_le_left (b := F.pre x' y')).trans (F.pre_le x y)
  have h' := (inf_le_right (a := F.pre x y)).trans (F.pre_le x' y')
  rw [← F.gc le_rfl (le_inf h h')]
  exact le_inf ((F.gc inf_le_left h).mpr inf_le_left)
    ((F.gc inf_le_right h').mpr inf_le_right)

@[simp] theorem img_self (x) : F.img x x = x :=
  le_antisymm ((F.img_le ..).trans (sup_le le_rfl le_rfl)) (F.le_img ..)

@[simp] theorem pre_self (x) : F.pre x x = x :=
  le_antisymm (F.pre_le ..) ((le_inf le_rfl le_rfl).trans (F.le_pre ..))

theorem img_clip (x y a) : F.img x (y ⊔ a) = F.img x y ⊔ a := by
  apply le_antisymm _ (sup_le (F.img_mono le_rfl le_sup_left)
    (le_sup_right.trans (F.le_img ..)))
  calc
    _ ≤ F.img (x ⊔ a) (y ⊔ a) := F.img_mono le_sup_left le_rfl
    _ = _ := by rw [F.img_sup, F.img_self]

theorem pre_clip (x y b) : F.pre x (y ⊓ b) = F.pre x y ⊓ b := by
  apply le_antisymm (le_inf (F.pre_mono le_rfl inf_le_left)
    ((F.pre_le ..).trans inf_le_right))
  calc
    _ = F.pre (x ⊓ b) (y ⊓ b) := by rw [F.pre_inf, F.pre_self]
    _ ≤ _ := F.pre_mono inf_le_left le_rfl

theorem gap_img_left (x x' a) :
    gap (F.img x a) (F.img x' a) ≤ gap x x' := by
  rw [F.gap_img (F.le_img _ _) (le_sup_left (b := x'))]
  exact gap_anti_right ((F.gc (F.le_img _ _) le_sup_right).mp le_rfl) x

theorem gap_img_le (x y x' y') :
    gap (F.img x y) (F.img x' y') ≤ gap x x' + gap y y' := by
  refine (gap_triangle _ (F.img x' y) _).trans (add_le_add (F.gap_img_left ..) ?_)
  calc
    _ ≤ gap (F.img x' (y' ⊔ y)) (F.img x' y') :=
      gap_mono_left (F.img_mono le_rfl le_sup_right) _
    _ = gap y (F.img x' y') := by
      rw [F.img_clip, gap_eq, gap_eq, sup_comm _ y, sup_assoc, sup_idem]
    _ ≤ _ := gap_anti_right (F.le_img ..) _

theorem gap_pre_left (x x' b) :
    gap (F.pre x b) (F.pre x' b) ≤ gap x x' := by
  rw [← F.gap_img (inf_le_right (a := x)) (F.pre_le _ _)]
  exact gap_mono_left ((F.gc inf_le_left (F.pre_le _ _)).mpr le_rfl) _

theorem gap_pre_le (x y x' y') :
    gap (F.pre x y) (F.pre x' y') ≤ gap x x' + gap y y' := by
  refine (gap_triangle _ (F.pre x' y) _).trans (add_le_add (F.gap_pre_left ..) ?_)
  calc
    _ ≤ gap (F.pre x' y) (F.pre x' (y ⊓ y')) :=
      gap_anti_right (F.pre_mono le_rfl inf_le_right) _
    _ = gap (F.pre x' y) y' := by rw [F.pre_clip, gap, gap, ← inf_assoc, inf_idem]
    _ ≤ _ := gap_mono_left (F.pre_le ..) _

@[ext] theorem ext (h : ∀ x y, F.img x y = G.img x y) : F = G := by
  have hi := funext (fun x => funext (h x))
  have hp : F.pre = G.pre := by
    funext x y
    apply le_antisymm
    · rw [← G.gc le_rfl (F.pre_le ..), ← h, F.gc le_rfl (F.pre_le ..)]
    · rw [← F.gc le_rfl (G.pre_le ..), h, G.gc le_rfl (G.pre_le ..)]
  cases F; cases G; cases hi; cases hp; rfl

instance : One (Clip L) where
  one := {
    img := (· ⊔ ·)
    pre := (· ⊓ ·)
    le_img _ _ := le_sup_right
    img_le _ _ := le_rfl
    pre_le _ _ := inf_le_right
    le_pre _ _ := le_rfl
    adj := by
      intro x y a b ha hb _
      calc
        _ = gap x y := by rw [gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr ha]
        _ = _ := by rw [inf_comm y b, gap, gap, ← inf_assoc, inf_eq_left.mpr hb]
  }

@[simp] theorem one_img (x a : L) : (1 : Clip L).img x a = x ⊔ a := rfl
@[simp] theorem one_pre (x b : L) : (1 : Clip L).pre x b = x ⊓ b := rfl

instance : Mul (Clip L) where
  mul F G := {
    img x a := F.img (G.img x a) a
    pre x b := G.pre (F.pre x b) b
    le_img _ _ := F.le_img ..
    img_le _ _ := (F.img_le ..).trans (sup_le (G.img_le ..) le_sup_right)
    pre_le _ _ := G.pre_le ..
    le_pre _ _ := (le_inf (F.le_pre ..) inf_le_right).trans (G.le_pre ..)
    adj := by
      intro x y a b ha hb hab
      rw [F.gap_img ha ((G.img_le ..).trans (sup_le hb hab))]
      exact G.gap_img ((le_inf ha hab).trans (F.le_pre ..)) hb
  }

theorem mul_img (x a) : (F*G).img x a = F.img (G.img x a) a := rfl
theorem mul_pre (x b) : (F*G).pre x b = G.pre (F.pre x b) b := rfl

@[simp] theorem img_sup_self (x a) : F.img (x ⊔ a) a = F.img x a := by
  simpa only [sup_idem, F.img_self, sup_eq_left.mpr (F.le_img x a)] using F.img_sup x a a a

instance : Monoid (Clip L) where
  one_mul F := by
    ext x a
    exact sup_eq_left.mpr (F.le_img x a)
  mul_one F := by
    ext x a
    exact F.img_sup_self x a
  mul_assoc _ _ _ := rfl

end Clip

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
