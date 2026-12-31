module

public import OAI.NumberTheory.Langlands.SplitBook
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.Linarith

/-!
# Readings agree for equal images/kernels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R S : Type*} [NonUnitalRing R] [MetricSpace S] [Zero S]

namespace SplitBook

private lemma eq_of {x y : S} (h : dist x 0 ^ 2 ≤ pairing x y)
    (k : dist y 0 ^ 2 ≤ pairing x y) : x = y := by
  apply dist_eq_zero.mp
  unfold pairing at h k
  nlinarith

lemma pos_eq_of_mul (P : SplitBook R S) {x y : R} (hx : VReg x) (hy : VReg y)
    (hxy : ∃ a, x * a = y) (hyx : ∃ b, y * b = x) :
    P.pos x = P.pos y := by
  apply eq_of
  · rw [P.pos_norm hx]
    obtain ⟨a, ha⟩ := hx
    exact P.pos_le_pair ⟨a, ha⟩ hy ⟨a, ha⟩ ⟨a * x, by rwa [← mul_assoc]⟩ hyx
  · rw [P.pos_norm hy]
    obtain ⟨b, hb⟩ := hy
    exact P.pos_le_pair hx ⟨b, hb⟩ ⟨b, hb⟩ hxy ⟨b * y, by rwa [← mul_assoc]⟩

lemma neg_eq_of_mul (P : SplitBook R S) {x y : R} (hx : VReg x) (hy : VReg y)
    (hxy : ∃ a, a * x = y) (hyx : ∃ b, b * y = x) :
    P.neg x = P.neg y := by
  apply eq_of
  · rw [P.neg_norm hx]
    obtain ⟨a, ha⟩ := hx
    exact P.neg_le_pair ⟨a, ha⟩ hy ⟨a, ha⟩ ⟨x * a, ha⟩ hyx
  · rw [P.neg_norm hy]
    obtain ⟨b, hb⟩ := hy
    exact P.neg_le_pair hx ⟨b, hb⟩ ⟨b, hb⟩ hxy ⟨y * b, hb⟩

end SplitBook

end OAI.NumberTheory.Langlands
