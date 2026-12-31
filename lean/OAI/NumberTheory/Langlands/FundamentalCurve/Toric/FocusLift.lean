module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FocusFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Focus.FocusSpot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Coupler
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Coupling the detected signal to the active target
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {l : Lens} {δ : ℝ}
variable {p : Picker H l δ} {s : Spin}


variable {ι : Type} [Fintype ι] [Nonempty ι] {Z U N : Reg R}
variable {w : Wheel ι Z} {t : ι → Grid s} {v : R.Place}

lemma Wheel.gap_le (w : Wheel ι Z) {x : ι → U.Cut} {a : ℝ} (h : ∀ i, gap ⊤ (x i) ≤ a) :
    gap ⊤ (w.spin x) ≤ Z.b.rank * a := by
  simp only [gap, top_inf_eq] at h ⊢
  rw [← w.spin_top, w.spin_rank, w.spin_rank, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i)
    (div_nonneg Z.pos.le (by positivity))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

namespace Focus

variable {F : Focus p s}

omit [Nonempty ι] in
lemma target_support (f : Coupler (Z ⊗ᵣ F.Y) (U ⊗ᵣ N)) {j : U.Cut}
    (h : ∀ i, f.aim (w.spoke i ⊗ₓ F.spot (t i).1) ≤ j ⊗ₓ ⊤)
    (S : Finset (Grid s)) :
    (f.pad F.P).map.push (w.spin (fun i => F.reading (t i) S)) ≤
      (j ⊗ₓ ⊤) ⊔ (⊤ ⊗ₓ ⊤ ⊗ₓ F.den) := by
  rw [Mor.push_le_iff]
  refine Finset.sup_le fun i _ => Mor.push_le_iff.mp ?_
  refine ((f.pad F.P).map.push_mono (Sb.tensor_mono le_rfl (F.reading_le (t i) S))).trans ?_
  rw [Sb.tensor_sup, Mor.push_sup]
  apply sup_le_sup
  · exact (f.aim_pad (h i) _).trans (Sb.tensor_mono le_rfl le_top)
  · exact f.aim_pad (by rw [band_top]; exact le_top) _

end Focus

private lemma finances {Z T W ε β B m r f N a q d : ℝ}
    (zp : 0 < Z) (tp : 0 < T) (wp : 0 < W) (bp : 0 < β)
    (fp : 0 < f)
    (loss : W * (m*W*ε) * f ≤ r/2)
    (small : (B + W * (3*f)) * ε < β * (r/2))
    (hi : 1 ≤ ε*T)
    (lo : (1 - m*W*ε)*Z ≤ N) (up : N ≤ Z)
    (den : a ≤ f)
    (codim : q ≤ Z * (W*a - r)) (due : d ≤ Z * (B * (ε*T))) :
    d + W * (N * (3*f)) < β*T * (W * (N*a) - q) := by
  have L : (Z - N)*a ≤ (m*W*ε*Z)*f :=
    (mul_le_mul_of_nonneg_left den (sub_nonneg.mpr up)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [lo]) fp.le)

  have G : Z * (r/2) ≤ W * (N*a) - q := by
    linarith only [codim, mul_le_mul_of_nonneg_left L wp.le,
      mul_le_mul_of_nonneg_left loss zp.le]
  have H : N ≤ Z*(ε*T) := up.trans (le_mul_of_one_le_right zp.le hi)
  linarith only [due, mul_le_mul_of_nonneg_left H (mul_pos wp fp).le,
    mul_lt_mul_of_pos_left small (mul_pos zp tp),
    mul_le_mul_of_nonneg_left G (mul_pos bp tp).le]

lemma Focus.Bright.lift [Excess R] [v.canSpec.Good] {ε β : ℝ} {F : Focus p s}
    (b : F.Bright w v t ε)
    (bp : 0 < β) (half : β ≤ 1/2)
    (loss : p.W * (p.m*p.W*ε) * l.f ≤ p.reserve / 2)
    (small : (p.budget + p.W * (3*l.f)) * ε < β * (p.reserve / 2))
    (ur : U.b.rank = p.W)
    (lo : (1 - p.m*p.W*ε)*Z.b.rank ≤ N.b.rank) (up : N.b.rank ≤ Z.b.rank)
    (f : Coupler (Z ⊗ᵣ F.Y) (U ⊗ᵣ N)) {j : U.Cut}
    (h : ∀ i, f.aim (w.spoke i ⊗ₓ F.spot (t i).1) ≤ j ⊗ₓ ⊤) :
    0 < rk ((lowered v s.T U.b j).hn.ge (-(2*β)*s.T)) := by
  obtain ⟨S,k,r⟩ := F.detects
  apply b.o.toPeriod.denominator (N ⊗ᵣ F.P).neutral (Z ⊗ᵣ F.E).neutral
    (f.pad F.P).int (f.pad F.P).epi (Focus.target_support f h S)
    (F.den_pays.pad N) bp.le half
  have codim := w.gap_le fun i => r (t i)
  rw [gap, top_inf_eq, Reg.rk_top, gap, top_inf_eq, Reg.rk_top] at codim
  rw [band, Sb.rk_tensor, Reg.rk_top, Reg.rank_tensor N, ← mul_sub, ur]
  apply finances Z.pos b.o.toPeriod.pos p.wp bp l.f_pos loss small b.hi lo up _ codim
  · exact (w.due_le_fee ..).trans (b.fund S k).bound
  · rw [F.pr]; exact sub_le_self _ (rk_nonneg _)
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
