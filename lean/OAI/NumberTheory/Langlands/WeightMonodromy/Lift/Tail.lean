module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.TubeFamily
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Relative
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps

/-!
# Approximating good periods by Laurent digits

We work in the tail ring (radii ≥ 1). Here the relative Laurent-Witt
subring, over *integral* tilts, is dense. Its elements have digits
with good sharps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

/-- Region for disk interpolation. -/
abbrev tail : Region := .plusTail 1 zero_lt_one

abbrev Tail [Theory] (p : ℕ) [Fact p.Prime] := Bt p (Cp p) tail

namespace Tail

open ArithmeticGeometry.Langlands

/-- Absolute integral tilt. -/
abbrev Abs (p : ℕ) [Fact p.Prime] := ↥(unitBall (Flat p))

/-- Relative integral tilt. -/
abbrev Rel (p : ℕ) [Fact p.Prime] (c : ℕ) :=
  ↥(unitBall (Tilt p (tube p c).core.R))

/-- Evaluation. -/
def ev (c : ℕ) (y : Tube p) : Rel p c →+* Abs p :=
  unitBall.map ((tube p c).core.evalTilt y) (fun _ => Family.norm_evalTilt ..)

variable {c : ℕ}

lemma approx (x : Rel p c) : Approx c (fun y => (ev c y x).val.sharp) :=
  (tube p c).core_le x.val.sharp.property

variable [Theory] [WittData]

/-- Embedding absolute Laurent-Witt into the tail ring. -/
abbrev curve (p : ℕ) [Fact p.Prime] : Laurent p (Abs p) →ₐ[ℚ_[p]] Tail p :=
  B.ofLaurent p (Flat p) tail

lemma curve_le (x : Laurent p (Abs p)) (r : ℝ) :
    ‖curve p x‖ ≤ r ↔ ∀ i : ℤ, ‖x.digit i‖ ≤ (p : ℝ)^i * r := by
  rw [B.norm_plusTail, B.gauss_ofLaurent_le_iff (show (1 : ℝ) ∈ tail from le_refl (1:ℝ))]
  simp_rw [Real.rpow_one, zpow_neg, inv_mul_le_iff₀ (zpow_pos (FF.p_pos p) _)]

abbrev wmap (p : ℕ) [Fact p.Prime] : AinfC p →+* Tail p := B.ofWitt p (Flat p) tail

lemma laurent {f : Tube p → Tail p} (hf : (tube p c).core.Good f)
    {r : ℝ} (hr : 0 < r) :
    ∃ Z : Laurent p (Rel p c), ∀ y, dist (f y) (curve p (Laurent.map (ev c y) Z)) ≤ r := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨Z, hZ⟩ := (B.denseRange_ofLaurent (show tail.plus from trivial)).exists_dist_lt x hr
  refine ⟨Z, fun y => ?_⟩
  have h := (tube p c).core.norm_atPt_le (x - B.ofLaurent _ _ _ Z) y
  rw [map_sub, hx, Family.atPt, B.map_ofLaurent, ← dist_eq_norm, ← dist_eq_norm] at h
  exact h.trans hZ.le

end Tail

section

variable {E : Type*} [PseudoMetricSpace E] [IsUltrametricDist E] {x y z : E} {r : ℝ}

lemma bridge (h : dist x y ≤ r) (k : dist y z ≤ r) : dist x z ≤ r :=
  (dist_triangle_max _ _ _).trans (max_le h k)

lemma pull_close (h : dist x y ≤ r) (k : dist x z ≤ r) : dist y z ≤ r :=
  bridge ((dist_comm ..).trans_le h) k

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
