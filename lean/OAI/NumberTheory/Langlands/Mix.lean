module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.CategoryTheory.Langlands.TailTensor
public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.TensorSb
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Slicing at an independent score

Used for the translation-of-scores lemma of Paper 4. A fixed generic score gives
an operation on increasing window-cut-valued functions, by joining tensor products of
the upper levels with the cuts. This respects sums and lengths (measure-theoretically
integrated on the domain). In particular we do not need to actually split
the generic score at the integral level.

Then, for Gaussian scores of large variance and windows controlled in terms
of corresponding complementary Gaussian tails, we derive the change of measure.

Main theorem interface: [MixAPI] [`LatticeModifications.ScaleScoreAPI`].
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

namespace Score

variable [GenericKit.{u}] {C : Ac.{u}}
variable [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [SemTensor C]
variable {X : FB C}
variable (A : Score (Sb (gen C X))) (H : ℝ)

variable {Y : C} in
/-- Join of rectangles with opposite nested factors. -/
def sliceMix (W : ℝ → Sb Y) : Sb (win H X ⊗ₒ Y) :=
  ⨆ y, (genRed H (A.ge y)).tensor (W y)

variable {Y : C}

theorem sliceMix_le_iff (W : ℝ → Sb Y) (S : Sb (win H X ⊗ₒ Y)) :
    A.sliceMix H W ≤ S ↔ ∀ y, (genRed H (A.ge y)).tensor (W y) ≤ S := iSup_le_iff


theorem tensor_le_sliceMix (W : ℝ → Sb Y) (y : ℝ) :
    (genRed H (A.ge y)).tensor (W y) ≤ A.sliceMix H W :=
  (A.sliceMix_le_iff H W _).mp le_rfl y

open Depths in
structure MixGood : Prop where
  mono {Y : C} : Monotone (A.sliceMix H (Y := Y))
  sup {Y : C} (W V : ℝ → Sb Y) :
    A.sliceMix H (W ⊔ V) = A.sliceMix H W ⊔ A.sliceMix H V
  bot {Y : C} :
    A.sliceMix H (⊥ : ℝ → Sb Y) = ⊥
  const {Y : C} (S : Sb Y) :
    A.sliceMix H (fun _ => S) = Sb.tensor ⊤ S
  rk {Y : C} (hk : Killed H Y) {W : ℝ → Sb Y} (hw : Monotone W) :
    rk (A.sliceMix H W) = ∫ y, rk (W y) ∂A.law
  inf {Y : C} (hk : Killed H Y) {W V : ℝ → Sb Y} (hw : Monotone W) (hv : Monotone V) :
    A.sliceMix H (W ⊓ V) = A.sliceMix H W ⊓ A.sliceMix H V
  push {Y Z : C} (f : Mor Y Z) (W : ℝ → Sb Y) :
    A.sliceMix H (fun y => f.push (W y)) = (win H X ◁ₐ f).push (A.sliceMix H W)
  tensor {Y Z : C} (W : ℝ → Sb Y) (S : Sb Z) :
    A.sliceMix H (fun y => (W y).tensor S) =
      (tAssoc _ _ _).hom.push ((A.sliceMix H W).tensor S)

end Score


section api
variable [GenericKit.{u}]

class MixAPI : Prop where
  good {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [Subsingleton (Eval C)] [SemTensor C] [TailTensor C]
    {X : FB C} (A : Score (Sb (gen C X))) (H : ℝ) : A.MixGood H

namespace Score

variable [MixAPI.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [Subsingleton (Eval C)] [SemTensor C] [TailTensor C]
variable {X : FB C}
variable (A : Score (Sb (gen C X))) (H : ℝ)
variable {Y : C}

theorem sliceMix_good : A.MixGood H := MixAPI.good A H

theorem sliceMix_finset_sup {ι : Type*} (s : Finset ι) (W : ι → ℝ → Sb Y) :
    A.sliceMix H (s.sup W) = s.sup (fun i => A.sliceMix H (W i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(A.sliceMix_good H).bot]
  | @insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, (A.sliceMix_good H).sup, ih]

open Depths in
theorem sliceMix_eq_of_le (hk : Killed H Y) {W : ℝ → Sb Y} (hw : Monotone W)
    (S : Sb (win H X ⊗ₒ Y))
    (hr : rk S ≤ ∫ y, rk (W y) ∂A.law)
    (hle : ∀ y, (genRed H (A.ge y)).tensor (W y) ≤ S) :
    A.sliceMix H W = S := by
  rw [← (A.sliceMix_good H).rk hk hw] at hr
  by_contra h
  exact (rk_strictMono (lt_of_le_of_ne ((A.sliceMix_le_iff ..).mpr hle) h)).not_ge hr

end Score
end api

namespace LatticeModifications

/-- Numerical change of measure at one microscope. -/
def ScaleScoreBound (m : Micro) (c δ : ℝ) : Prop :=
  ∀ {a b : NNReal}, m.peak ≤ (a : ℝ) → (a : ℝ) + (b : ℝ) = m.peak ^ 2 →
    ∀ {T : ℝ}, 0 ≤ T → ∀ {f : ℝ → ℝ}, Monotone f → (∀ y, 0 ≤ f y) →
      (∀ y, f y ≤ T * (gaussianReal 0 b).real (Set.Ici (m.peak ^ 2 - c - y))) →
        ∀ {t : ℝ}, |t| ≤ c →
          |(∫ y, f (y - t) ∂gaussianReal 0 a) -
             Real.exp (-t) * ∫ y, f y ∂gaussianReal 0 a| ≤ δ * T * m.leafTail 0

class ScaleScoreAPI : Prop where
  eventual (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in comap Micro.M atTop, ScaleScoreBound m c δ


variable [GenericKit.{u}] [MixAPI.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [Subsingleton (Eval C)] [SemTensor C] [TailTensor C]
variable {X : FB C} {Y : C}

/-- Length estimate with translated slice. -/
theorem ScaleScoreBound.rk {m : Micro} {c δ : ℝ} (h : ScaleScoreBound m c δ)
    {H : ℝ} (hk : Depths.Killed H Y)
    {A : Score (Sb (gen C X))} {a b : NNReal} (hl : A.law = gaussianReal 0 a)
    (ha : m.peak ≤ (a : ℝ)) (hab : (a : ℝ) + (b : ℝ) = m.peak ^ 2)
    {T : ℝ} (hT : 0 ≤ T) {W : ℝ → Sb Y} (hW : Monotone W)
    (hw : ∀ y, rk (W y) ≤ T * (gaussianReal 0 b).real (Set.Ici (m.peak ^ 2 - c - y)))
    {t : ℝ} (ht : |t| ≤ c) :
    |rk (A.sliceMix H (fun y => W (y - t))) - Real.exp (-t) * rk (A.sliceMix H W)| ≤ δ * T * m.leafTail 0 := by
  have wt : Monotone (fun y => W (y - t)) := fun _ _ hy => hW (sub_le_sub_right hy _)
  rw [(A.sliceMix_good H).rk hk hW, (A.sliceMix_good H).rk hk wt, hl]
  exact h ha hab hT (rk_strictMono.monotone.comp hW)
    (fun y => by exact (Sb.rk_bot Y).ge.trans <| rk_strictMono.monotone (bot_le (a := W y)))
    hw ht

end LatticeModifications
end OAI.NumberTheory.Langlands
