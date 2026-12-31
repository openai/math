module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxKit.Tax
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Vibrant
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxKit.TaxNoise
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Steer
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LinkSp
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Sector cost estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {Z : Reg R} {ι : Type} [Fintype ι] [Nonempty ι]
variable [NeutralTensor R]

namespace Wheel

open Combinatorics.Langlands
open BS Link
variable (w : Wheel ι Z)
open _root_.MeasureTheory

omit [Nonempty ι] [NeutralTensor R] in
private lemma pi_d1 (F G : ι → BS A) :
    (Score.pi fun i => (F i).s).d1 (Score.pi fun i => (G i).s) =
      ∑ i, (F i).s.d1 (G i).s := by
  simp_rw [Score.d1_eq_integral, Score.ge_pi, rdist_pi]
  exact integral_finsetSum _ (fun i _ => Score.integrable_rdist_ge (F i).l1 (G i).l1)

lemma d₁_steer (F G : ι → BS A) :
    (w.steer F).d₁ (w.steer G) = (∑ i, (F i).d₁ (G i)) / Fintype.card ι := by
  have z : 0 < (w.steering A).scale := div_pos Z.pos (by positivity)
  unfold BS.d₁
  simp only [steer, RankHom.nd1_mapScore _ z]
  unfold Score.nd1
  rw [pi_d1, rk_pi, ← Finset.sum_div]
  simp only [Pi.top_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

structure Season (v : R.Place) (T : ℝ) : Prop where
  period : Period v T
  vibrant : w.Vibrant v T
  kit : TaxKit v T

namespace Season
variable {w} {v : R.Place} {T : ℝ} (k : w.Season v T)
include k

lemma mv (F : ι → BS A) (e : Link A B) :
    w.cost v T (fun i => (F i).mv e) = w.cost v T F := by
  rw [cost, cost, steer_mv, k.kit.mv]

lemma lip {F G : ι → BS A} {c : ℝ} (h : ∀ i, (F i).d₁ (G i) ≤ c) :
    w.cost v T F ≤ w.cost v T G + c := by
  apply sub_le_iff_le_add'.mp
  apply (k.kit.lip ..).trans
  rw [d₁_steer, div_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma free {F : BS A} (h : F.Free) :
    w.cost v T (fun _ => F) = 0 := by
  rw [cost, steer_const, k.kit.pad, k.kit.free h]

lemma pad (B : Reg R) (F : ι → BS A) :
    w.cost v T (fun i => (0 : BS B) ⊗ₛ F i) = w.cost v T F := by
  rw [cost, cost, steer_left, k.kit.mv, k.kit.pad]

lemma trail (F : ι → BS A) (B : Reg R) :
    w.cost v T (fun i => F i ⊗ₛ (0 : BS B)) = w.cost v T F := by
  rw [← k.mv _ (braid ..)]
  simp only [mv_braid, k.pad]

lemma ind (x : ι → A.Cut) :
    w.cost v T (fun i => BS.ind (x i)) =
      dueMin v T (Z ⊗ᵣ A).b (sp v T _ (w.spin x)) / (T * (Z ⊗ᵣ A).b.rank) := by
  rw [cost, steer_ind, k.kit.ind]

variable [v.canSpec.Good]

lemma remove {F : BS B} (m : F.mean = 0) (x : ι → A.Cut) :
    w.cost v T (fun i => BS.ind (x i)) ≤ w.cost v T (fun i => F ⊗ₛ BS.ind (x i)) := by
  rw [cost, cost, steer_before, k.kit.mv, steer_ind]
  exact k.kit.remove m _

lemma add {F G : ι → BS A} (h : ∀ i, Joint v T A.b (F i).s (G i).s) :
    w.cost v T (fun i => F i + G i) ≤ w.cost v T F + w.cost v T G := by
  rw [cost, steer_add]
  exact k.kit.add (k.vibrant.joint k.period h)

lemma mix {F G : ι → BS A} (h : ∀ i, Joint v T A.b (F i).s (G i).s)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {c : ℝ}
    (a : w.cost v T F ≤ c) (b : w.cost v T G ≤ c) :
    w.cost v T (fun i => (F i).mix (G i) t) ≤ c := by
  rw [cost, steer_mix]
  refine (k.kit.mix (k.vibrant.joint k.period h) ht).trans ?_
  unfold cost at a b
  nlinarith [ht.1, ht.2]

variable [Excess R]

omit [Nonempty ι] in
lemma joint_stereo {F G : BS A} (f : F.Free) (g : G.Free)
    (x : B.Cut) (e : Link (A ⊗ᵣ B) C) :
    Joint v T C.b ((F ⊗ₛ BS.ind x).mv e).s ((G ⊗ₛ BS.ind x).mv e).s :=
  Joint.mv e (TaxKit.joint_ind (Joint.free k.period A.neutral f g) x)

lemma add_hold {F G : BS A} (f : F.Free) (g : G.Free)
    (x : B.Cut) (e : ι → Link (A ⊗ᵣ B) (A ⊗ᵣ B))
    (h : ∀ i, (G ⊗ₛ (0 : BS B)).mv (e i) = G ⊗ₛ 0) :
    w.cost v T (fun i => ((F+G) ⊗ₛ BS.ind x).mv (e i)) ≤
      w.cost v T (fun i => (F ⊗ₛ BS.ind x).mv (e i)) := by
  have j : Joint v T (A ⊗ᵣ B).b (F ⊗ₛ BS.ind x).s (G ⊗ₛ 0).s := by
    simpa [tensor_s] using!
      (Joint.free k.period A.neutral f g).tensor_ind x zero_le_one le_rfl
  have b := k.add (fun i => Joint.mv (e i) j)
  simp_rw [← mv_add, ← add_tensor, add_zero] at b
  simp_rw [h] at b
  rwa [k.trail, k.free g, add_zero] at b

end Season
end Wheel
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
