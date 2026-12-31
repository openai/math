module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerPole
public import OAI.NumberTheory.Langlands.LatticeModifications.Mer
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Congr

/-!
# Integral versus meromorphic agreements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

namespace Tags

open ArithmeticGeometry.Langlands

variable {δ : ℝ}

lemma radius (p : ℕ) [Fact p.Prime] (δ : ℝ) :
    pRad p (δ / Real.log p) = Real.exp (-δ) := by
  simpa [neg_div] using pRad_log p (Real.exp_pos (-δ))

lemma mem_integralDepth_iff_mer (x : A) :
    x ∈ integralDepth p K δ ↔ ‖WB.of x‖ ≤ Real.exp (-δ) := by
  rw [integralDepth, ← WB.deep_of, Deep, radius]

lemma mem_depth_iff_mer (x : R) :
    x ∈ depth p K δ ↔ ‖MF.of x‖ ≤ Real.exp (-δ) := by
  rw [depth, ← MF.deep_of, Deep, radius]

end Tags

namespace Gauge

variable {δ : ℝ}

lemma congr_iff_agrees {S T : Type} [CommRing S] [NormedCommRing T]
    (I : Ideal S) (f : S →+* T) (hf : ∀ x, x ∈ I ↔ ‖f x‖ ≤ Real.exp (-δ))
    (x y : Gauge n E S) :
    Congr I x y ↔ Agrees (map f x) (map f y) δ := by
  have key (a b : Gauge n E S) :
      Congr I a b ↔ MatFamily.Pole (matrix (map f a) - matrix (map f b)) (-δ) := by
    simp_rw [congr_iff, hf, map_sub]; rfl
  rw [Agrees, ← map_inv, ← map_inv, ← key, ← key]
  exact ⟨fun h => ⟨h,h.inv⟩, And.left⟩

lemma congr_integral_iff (x y : Gauge n E A) :
    Congr (Tags.integralDepth p K δ) x y ↔ Agrees (map WB.of x) (map WB.of y) δ :=
  congr_iff_agrees _ _ Tags.mem_integralDepth_iff_mer ..

lemma congr_depth_iff_mer (x y : Gauge n E R) :
    Congr (Tags.depth p K δ) x y ↔ Agrees (map MF.of x) (map MF.of y) δ :=
  congr_iff_agrees _ _ Tags.mem_depth_iff_mer ..

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
