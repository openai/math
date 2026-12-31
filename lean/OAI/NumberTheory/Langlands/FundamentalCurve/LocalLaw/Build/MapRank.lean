module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RMap

/-!
# Rank calculations for invariant endomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


variable {L : Type} [Lattice L] [Ranked L] {x y z : L}

theorem gap_sup_left (h : z ≤ y) (x : L) : gap (x ⊔ z) y = gap x y := by
  rw [gap_eq,gap_eq,sup_assoc,sup_eq_right.mpr h]

theorem gap_inf_right (h : x ≤ z) (y : L) : gap x (y ⊓ z) = gap x y := by
  rw [gap,gap,inf_comm y z, ← inf_assoc,inf_eq_left.mpr h]

theorem gap_of_le (h : y ≤ x) : gap x y = rk x - rk y := by
  rw [gap,inf_eq_right.mpr h]

variable [BoundedOrder L] (F : RMap L)

theorem rk_img (x) :
    rk (F.img x) = rk x - rk (x ⊓ F.pre ⊥) + rk (⊥ : L) := by
  have h := F.gap_img x ⊥
  rw [gap_of_le bot_le,gap] at h
  linarith

theorem rk_pre (x) :
    rk (F.pre x) = rk (⊤ : L) - rk (F.img ⊤) + rk (F.img ⊤ ⊓ x) := by
  have h := F.gap_img ⊤ x
  rw [gap_of_le (show F.pre x ≤ ⊤ from le_top), gap] at h
  linarith

theorem rk_null :
    rk (F.pre ⊥) + rk (F.img ⊤) = rk (⊤ : L) + rk (⊥ : L) := by
  rw [rk_img, top_inf_eq]
  ring


/-- All of the part in the target has bounded lifts already inside the source. -/
theorem img_inf (x y) : F.img (x ⊓ F.pre y) = F.img x ⊓ y := by
  refine eq_of_le_of_rk_ge
    (le_inf (F.img_mono inf_le_left) ((F.gc ..).mpr inf_le_right)) ?_
  rw [rk_img F (_ ⊓ _), inf_assoc, inf_eq_right.mpr (F.pre_mono bot_le)]
  have h := F.gap_img x y
  unfold gap at h
  have k := rk_img F x
  linarith

theorem pre_sup (x y) : F.pre (F.img x ⊔ y) = x ⊔ F.pre y := by
  refine (eq_of_le_of_rk_ge
    (sup_le ((F.gc ..).mp le_sup_left) (F.pre_mono le_sup_right)) ?_).symm
  have u := F.gap_img ⊤ (F.img x ⊔ y)
  have v := F.gap_img ⊤ y
  rw [gap_of_le (show _ ≤ (⊤ : L) from le_top),gap_eq] at u v
  rw [← sup_assoc,sup_eq_left.mpr (F.img_mono le_top)] at u
  have e := F.gap_img x y
  rw [gap_eq,gap_eq] at e
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
