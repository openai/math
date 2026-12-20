module

public import OAI.NumberTheory.ShaFiniteness.Flags.Meter
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Gate action on flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

variable {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)

lemma cut_gateAct (x : X) (t : ℝ) : cut (gateAct ρ g x) t = ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t

@[simp] lemma gateAct_one (x : X) : gateAct ρ 1 x = x := by
  apply cut_ext; intro t
  rw [cut_gateAct, map_one]; rfl

lemma gateAct_mul (h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext; intro t
  simp only [cut_gateAct, map_mul, RIso.mul_apply]

@[simp] lemma gateAct_inv_cancel (x : X) :
    gateAct ρ g (gateAct ρ g⁻¹ x) = x := by
  rw [← gateAct_mul, mul_inv_cancel, gateAct_one]

@[simp] lemma inv_gateAct_cancel (x : X) :
    gateAct ρ g⁻¹ (gateAct ρ g x) = x := by
  rw [← gateAct_mul, inv_mul_cancel, gateAct_one]

lemma isometry_gateAct : Isometry (gateAct ρ g) :=
  (ρ g).isometry_push

@[simp] lemma dist_gateAct (x y : X) : dist (gateAct ρ g x) (gateAct ρ g y) = dist x y :=
  (isometry_gateAct ρ g).dist_eq ..

@[simp] lemma gateAct_zero : gateAct ρ g 0 = 0 := (ρ g).toPush.push_zero

@[simp] lemma size_gateAct (x : X) : size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero ρ g, dist_gateAct, size]

@[simp] lemma pair_gateAct (x y : X) : pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := by
  simp [pair]

@[simp] lemma len_gateAct (x : X) : len (gateAct ρ g x) = len x :=
  ((ρ g).embed.toGrade.len_push x).trans (one_mul _)

@[simp] lemma gap_gateAct (x y : X) : gap (gateAct ρ g x) (gateAct ρ g y) = gap x y :=
  ((ρ g).embed.gap_push x y).trans (one_mul _)

@[simp] lemma displ_gateAct (x y : X) :
    displ (gateAct ρ g x) (gateAct ρ g y) = displ x y :=
  ((ρ g).embed.displ_push x y).trans (by simp)

@[simp] lemma marginal_gateAct (x : X) :
    displ 0 (gateAct ρ g x) = displ 0 x := by
  simpa using displ_gateAct ρ g 0 x

lemma gateAct_dil (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) :=
  (ρ g).toPush.push_dil ..

lemma gateAct_cadd (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) :=
  (ρ g).embed.push_cadd ..

lemma gateAct_chord (x y : X) (t : I) :
    gateAct ρ g (chord x y t) = chord (gateAct ρ g x) (gateAct ρ g y) t :=
  (ρ g).embed.push_chord ..

lemma gateAct_shift (x : X) (s : ℝ) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s :=
  (ρ g).toPush.push_shift ..

lemma gateAct_clip (x : X) (a b : ℝ) :
    gateAct ρ g (clip x a b) = clip (gateAct ρ g x) a b :=
  (ρ g).toPush.push_clip ..

lemma gateAct_inf (x y : X) :
    gateAct ρ g (x ⊓ y) = gateAct ρ g x ⊓ gateAct ρ g y :=
  (ρ g).embed.push_inf ..

lemma gateAct_sup (x y : X) :
    gateAct ρ g (x ⊔ y) = gateAct ρ g x ⊔ gateAct ρ g y :=
  (ρ g).embed.push_sup ..

end OAI.NumberTheory.ShaFiniteness
