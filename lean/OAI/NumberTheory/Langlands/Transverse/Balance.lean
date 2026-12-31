module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Tactic.LinearCombination

/-!
# Transverse projections: strong balance API

Simultaneous projection to an arbitrary target with maximal rank on balanced inputs.
Applies also with overlaps (e.g. shared module coefficient X).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- The few rank properties needed for the finite construction. -/
structure Weighting (r : C → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ r X
  unit : r (tUnit C) = 1
  mul : ∀ X Y, r (X ⊗ₒ Y) = r X * r Y
  bip : ∀ X Y, r (bip X Y) = r X + r Y
  copies : ∀ (ι : Type) [Fintype ι] (X : C),
    r (bipro (fun _ : ι => X)) = Fintype.card ι * r X

variable {P : PP C}

/-- Compatible predicate system (rank need not be faithful). -/
structure Eval (r : C → ℝ) (T : TensorPP P.toRawPP) (L : P.Length) : Prop where
  mono : L.Mono
  cyl : ∀ (B : C) {X} (D : P.pred X), L (T.cyl B D) = L D * r B

def scale (L : P.Length) : ℝ :=
  L (⊤ : P.pred (tUnit C))

/-- Balance at threshold y with defect η. -/
def Balanced (r : C → ℝ) (T : TensorPP P.toRawPP) (L : P.Length) {X : C}
    (D : P.pred X) (y η : ℝ) : Prop :=
  ∀ (B : C) (U : P.pred B), L (T.rect U D) ≤ L U * y + η * r B

/-- Amplified arrow has small kernel on any balanced input. -/
def Projects (r : C → ℝ) {X W Z : C}
    (f : Mor (X ⊗ₒ W) Z) (y ε : ℝ) : Prop :=
  ∀ ⦃Q : PP C⦄ ⦃T : TensorPP Q.toRawPP⦄ ⦃L : Q.Length⦄, Eval r T L →
    ∀ ⦃D : Q.pred X⦄ ⦃η : ℝ⦄, Balanced r T L D y η →
      L (T.cyl W D ⊓ Q.pre f ⊥) ≤ (η + scale L * ε) * r W

def Approx (r : C → ℝ) : Prop :=
  ∀ (X Y : C) (w ε : ℝ), 0 < w → 0 < ε →
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), r W = w ∧ Projects r f (r Y) ε

/-- Universal simultaneous projection property (strong form). -/
structure Strong (r : C → ℝ) : Prop where
  all_sizes : ∀ t : ℝ, 0 ≤ t → ∃ X : C, r X = t
  project : ∀ X Y : C,
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), r W = 1 ∧ Projects r f (r Y) 0

/-- Approximate projection theorem. -/
class ApproxAPI : Prop where
  approx : ∀ {A : Ac.{0}} [Tensor A] [QLinear A] {r : A → ℝ},
    Weighting r → (∀ t : ℝ, 0 ≤ t → ∃ X : A, r X = t) → Approx r

end OAI.NumberTheory.Langlands.Transverse

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ}
variable {P : PP C} {T : TensorPP P.toRawPP} {L : P.Length}
variable {X Y : C}

namespace Eval

variable (h : Eval r T L)
include h

theorem nonneg (D : P.pred X) : 0 ≤ L D :=
  L.bot ▸ h.mono bot_le

theorem scale_nonneg : 0 ≤ scale L :=
  h.nonneg _

theorem map_le (f : Mor X Y) (D : P.pred X) :
    L (P.map f D) ≤ L D := by
  rw [L.add f D]
  exact le_add_of_nonneg_left (h.nonneg _)

theorem map_hom (e : IsoA X Y) (D : P.pred X) :
    L (P.map e.hom D) = L D := by
  apply le_antisymm (h.map_le _ _)
  simpa only [P.map_inv_hom] using h.map_le e.inv (P.map e.hom D)

theorem map_inv (e : IsoA X Y) (D : P.pred Y) :
    L (P.map e.inv D) = L D :=
  h.map_hom e.symm D

theorem top (X : C) : L (⊤ : P.pred X) = scale L * r X := by
  rw [scale, ← h.cyl, T.cyl_top]
  simpa only [P.map_hom_top] using h.map_hom (tLUnit X) ⊤

theorem upper (D : P.pred X) : L D ≤ scale L * r X := by
  rw [← h.top]
  exact h.mono le_top

theorem rect_comm (D : P.pred X) (U : P.pred Y) :
    L (T.rect D U) = L (T.rect U D) := by
  rw [← T.braid_rect D U, h.map_hom]

theorem lcyl (B : C) (D : P.pred X) :
    L (T.lcyl B D) = L D * r B := by
  rw [TensorPP.lcyl, h.map_hom, h.cyl]

end Eval

variable {D : P.pred X} {y η : ℝ}

namespace Balanced

theorem shift (hb : Balanced r T L D y η) (h : Eval r T L) (y' : ℝ) :
    Balanced r T L D y' (η + scale L * max (y - y') 0) := by
  intro B U
  have hu : L U * (y - y') ≤ scale L * r B * max (y - y') 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (h.nonneg U) |>.trans
      (mul_le_mul_of_nonneg_right (h.upper U) (le_max_right _ _))
  linear_combination hb B U + hu

theorem nonneg (hb : Balanced r T L D y η) (h : Eval r T L)
    (hw : Weighting r) : 0 ≤ η := by
  have h₀ := hb (tUnit C) ⊥
  rw [L.bot, hw.unit, zero_mul, mul_one, zero_add] at h₀
  exact (h.nonneg _).trans h₀

theorem ambient (h : Eval r T L) (D : P.pred X) : Balanced r T L D (r X) 0 := by
  intro B U
  rw [zero_mul, add_zero, ← h.cyl]
  exact h.mono inf_le_left

end Balanced

variable {W Z : C} {f : Mor (X ⊗ₒ W) Z} {ε : ℝ}

theorem Projects.image (hf : Projects r f y ε)
    (h : Eval r T L) (hb : Balanced r T L D y η) :
    (L D - η - scale L * ε) * r W ≤ L (P.map f (T.cyl W D)) := by
  linear_combination hf h hb + L.add f (T.cyl W D) - h.cyl W D

theorem projects_iff_image : Projects r f y ε ↔
    ∀ ⦃Q : PP C⦄ ⦃T : TensorPP Q.toRawPP⦄ ⦃L : Q.Length⦄,
      Eval r T L → ∀ ⦃D : Q.pred X⦄ ⦃η : ℝ⦄, Balanced r T L D y η →
        (L D - η - scale L * ε) * r W ≤ L (Q.map f (T.cyl W D)) := by
  refine ⟨fun hf _ _ _ h _ _ hb => hf.image h hb, ?_⟩
  intro H Q T L h D _ hb
  linear_combination H h hb - L.add f (T.cyl W D) + h.cyl W D

theorem Projects.image_balanced (hf : Projects r f y ε)
    (h : Eval r T L) {d : ℝ} (hd : L D = scale L * d)
    (hb : Balanced r T L D d 0) :
    scale L * (min d y - ε) * r W ≤ L (P.map f (T.cyl W D)) := by
  apply le_trans _ (hf.image h (hb.shift h y))
  rw [hd]
  rcases le_total d y with hd | hd
  · rw [max_eq_right (sub_nonpos.mpr hd), min_eq_left hd]
    linear_combination
  · rw [max_eq_left (sub_nonneg.mpr hd), min_eq_right hd]
    linear_combination

end OAI.NumberTheory.Langlands.Transverse
