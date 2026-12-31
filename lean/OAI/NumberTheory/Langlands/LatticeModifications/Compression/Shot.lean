module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Snapshot.SinglePatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI

/-!
# Shot calibration

The one-message part of PatchLaws: retirement cost and calibrated
activation displacement to rapid accuracy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Subsingleton B]
  {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
  {m : Msg ι B M} {J : Mark ι B D}
  {b : Budget} {w T : ℝ} {x : State H D.lab} {u : Smooth ι M}

namespace Snapshot

variable [RealAPI] [ReadAPI] [ReadingComparisonResults] [ThermalAPI]

omit [RealAPI] [ReadAPI] [ReadingComparisonResults] [ThermalAPI] in
private lemma budget {C d z e T r S a b u : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (ha : |a - S * |z| * T * r| ≤ C * (e + d * |z|) * d * |z| * T * r)
    (hb : a ≤ b + u * T * r) :
    (S * |z| - 2 * C * (d * z) ^ 2 - (u + C * e ^ 2)) * T * r ≤ b := by
  rw [show (d * z) ^ 2 = (d * |z|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
  generalize |z| = y at *
  have h : e * (d * y) ≤ (d * y) ^ 2 + e ^ 2 := by nlinarith [sq_nonneg (e - d * y)]
  have h := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hC hT) hr)
  linarith only [(abs_le.mp ha).1, hb, h]

lemma Accurate.lower {s : Snapshot ι B M} (h : s.Accurate m J b)
    (hs : s.discrepancy m ≤ 3 * b.δ) (hu : m.smooth = some u)
    (j : ℤ) (hj : |u.scale.step j| ≤ 1)
    (g : Good H w) (cap : Caps D x 0 T) :
    (speed H w u.scale * |u.scale.step j| -
      2 * thermalC * (u.scale.d.val * u.scale.step j) ^ 2 - stepError b) * T * √w ≤
      dist (compress m J T x) (compress (m.step u j) J T x) := by
  have hp : s.p.b.Supports (some u) := by
    rw [←hu]; change s.p.b.Supports (s.msg m).smooth
    rw [h.panel.smooth]
    exact s.p.b.supports_pull h.panel.supports _
  refine budget (zero_le_one.trans one_le_thermalC) cap.le (Real.sqrt_nonneg _) ?_
    (h.error hs hu j hj g cap)
  simpa only [sub_zero] using g.thermal.step s.p.b u (h.msg.fair _ hu) hp b.δ_pos.le
    b.δ_le h.box cap.le 0 j

end Snapshot

namespace Shot
variable [RealAPI] [ReadAPI] [ReadingComparisonResults] [ThermalAPI] [StructuralAPI]
  {S : ℝ} (s : Shot m J b S) (g : Good H w) (cap : Caps D x 0 T)

include s g cap

lemma lower (hu : m.smooth = some u) (j : ℤ) (hj : |u.scale.step j| ≤ 1) :
    (speed H w u.scale * |u.scale.step j| -
      2 * thermalC * (u.scale.d.val * u.scale.step j) ^ 2 - Snapshot.stepError b) * T * √w ≤
      dist (compress m J T x) (compress (m.step u j) J T x) := by
  have ok : OK w m J T x := ⟨g, s.msg, s.accurate.mark, cap⟩
  have ok' : OK w (m.step u j) J T x := ⟨g, s.msg.step .., s.accurate.mark, cap⟩
  let v : Smooth ι (M.prod s.P) := {u with bit := u.bit ∘ Prod.fst}
  have eq : (m.extend s.P).smooth = some v := by simp [Msg.extend, Msg.pull, hu, v]
  rw [←dist_tens_tens_right _ _ (0 : State H s.P), ←(ok.structural.pad s.P).2.1,
    ←(ok'.structural.pad s.P).2.1]
  exact s.accurate.lower s.close eq j hj g cap

lemma cost_le [ActAPI] [RayAPI] :
    cost m J T x ≤ Snapshot.bill b * T * w := by
  have ok : OK w m J T x := ⟨g, s.msg, s.accurate.mark, cap⟩
  rw [←(ok.structural.pad s.P).2.2]
  exact s.accurate.cost_le g cap s.size

end Shot
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
