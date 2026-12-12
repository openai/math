module

public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedInequality
public import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! # Theorem A from the closed-point form -/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

section

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProper π]

lemma AlgPoint.rank_le (x : AlgPoint π (AlgebraicClosure K)) {r : ℕ}
    (hr : Module.finrank K x.field ≤ r) :
    Module.finrank ℚ x.field ≤ r * Module.finrank ℚ K := by
  rw [← Module.finrank_mul_finrank ℚ K x.field, mul_comm]
  exact Nat.mul_le_mul_right _ hr

lemma IsWeilHeight.near [IsIntegral X] {L : X.Line}
    {h : AlgPoint π (AlgebraicClosure K) → ℝ} (hh : IsWeilHeight L h) :
    ∃ f : X → ℝ, IsWeil L f ∧ ∃ C : ℝ, ∀ x, |h x - f x.support| ≤ C := by
  obtain ⟨m, H, C, hC⟩ := hh
  obtain ⟨f, hf, hf'⟩ := (cvHeights π).exactHeight m H
  refine ⟨f, hf, C, fun x => ?_⟩
  rw [← x.support_desc, ← hf' _ _ one_ne_zero]
  exact hC x

end

namespace WeilProof

@[expose] def Near {ι : Type*} (f g : ι → ℝ) : Prop := ∃ C : ℝ, ∀ i, |f i - g i| ≤ C

lemma Near.symm {ι : Type*} {f g : ι → ℝ} (h : Near f g) : Near g f :=
  let ⟨C, hc⟩ := h
  ⟨C, fun i => (abs_sub_comm ..).trans_le (hc i)⟩

lemma Near.trans {ι : Type*} {f g k : ι → ℝ} (h : Near f g) (h' : Near g k) : Near f k :=
  let ⟨C, hc⟩ := h
  let ⟨D, hd⟩ := h'
  ⟨C + D, fun i => (abs_sub_le _ _ _).trans (add_le_add (hc i) (hd i))⟩

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π]
variable {L : X.Line}
local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)
variable {h : AlgPoint π (AlgebraicClosure K) → ℝ}

lemma exists_height (π : X ⟶ Sp K) [IsProper π] (L : X.Line) :
    ∃ h : Funcs π, IsWeilHeight L h := by
  obtain ⟨m⟩ := (cvHeights π).model L
  obtain ⟨H⟩ := (cvHeights π).metric L
  exact ⟨fun x => cvHeight m H x.desc 1, m, H, 0, by simp⟩

lemma lift {f : X → ℝ} (hf : IsWeil L f) :
    IsWeilHeight L h ↔ Near h (fun x => f x.support) := by
  have aux (m : LineModel π L) (H : HermitianMetric L) :
      Near (fun x : AlgPoint π (AlgebraicClosure K) => f x.support)
        (fun x => cvHeight m H x.desc 1) := by
    obtain ⟨C, hC⟩ := ((cvHeights π).iff m H f).mp hf
    exact ⟨C, fun x => by simpa only [x.support_desc] using hC x.desc⟩
  constructor
  · rintro ⟨m, H, hm⟩
    exact Near.trans hm (aux m H).symm
  · intro hn
    obtain ⟨m⟩ := (cvHeights π).model L
    obtain ⟨H⟩ := (cvHeights π).metric L
    exact ⟨m, H, hn.trans (aux m H)⟩

end WeilProof

open WeilProof

theorem truncatedBound_of_closedPoints (h : ClosedPointTruncatedBound) : AlgebraicPoint.TruncatedHeightInequality := by
  intro K _ _ X π _ _ _ D hD A hA M r hr ε hε
  obtain ⟨k', hk'⟩ := heightSpec.exists_height π (logCanonical π D)
  obtain ⟨a', ha'⟩ := heightSpec.exists_height π A
  obtain ⟨Z, hc, hp, hs, C, hC⟩ := h π D hD M A hA k' a' hk' ha' r hr ε hε
  refine ⟨Z, hc, hp, hs, fun k a hk ha => ?_⟩
  obtain ⟨C₁, h₁⟩ := (lift hk').mp hk
  obtain ⟨C₂, h₂⟩ := (lift ha').mp ha
  refine ⟨C + C₁ + ε * C₂, fun x hx hd => ?_⟩
  have H := hC x.desc (by rwa [x.support_desc]) (x.rank_le hd)
  rw [x.support_desc] at H
  linarith only [H, (abs_le.mp (h₁ x)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (h₂ x)).1 hε.le]

end OAI.NumberTheory.Vojta.Geometry
