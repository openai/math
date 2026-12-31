module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Tracer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global

/-!
# Tracing horizontal translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections Filter _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac Topology

variable {s : Scale} {B : Base} (r : Realization s B)
  {G : Type} [Finite G] {w c : ℝ} {S : SectorRay B G}

lemma head_fullM {F : Type} [CommRing F] :
    headM (R := F) s w w = Mat.id _ := by
  funext i
  ext j k
  simp only [headM, Matrix.diagonal_apply, Mat.id, Mat.ofFn, Matrix.of_apply]
  by_cases e : j = k
  · simp [e,k.isLt]
  · simp [e,Ne.symm e]

lemma head_zeroM {F : Type} [CommRing F] :
    headM (R := F) s w 0 = 0 := by
  funext i
  ext j k
  simp [headM, Matrix.diagonal_apply, wid_zero]

lemma slice_full : (axes r w).slice 0 w = aid _ := by
  change r.map (F := ⊥) (bin s w) (bin s w) (headM s w w) -
    r.map (F := ⊥) (bin s w) (bin s w) (headM s w 0) = _
  rw [head_fullM, head_zeroM, (r.good _).id, (r.good _).zero rfl, sub_zero]
  rfl

def rayTrack (S : SectorRay B G) (s : Scale) (w c : ℝ) (g : G) : Track (bin s w).space :=
  mark s w (c * S.δ g)

variable {a b : ℝ}

local notation "T" => HB.twist (axes r w) S c

open Arith (manyTwist)

lemma upper_slice (g : (axes r w).Gauge S c (T).form)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    (T).Budget (shelf r w) ((axes r w).slice a b) (manyTwist S.v (S.fee c a ⊔ S.fee c b)) :=
  Arith.Bundle.budget_form_iff.mpr (g.upper a b ha hab hb)

lemma lower_slice (g : (axes r w).Gauge S c (T).form)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    (shelf r w).Budget T ((axes r w).slice a b)
      (manyTwist S.v (-(S.fee c a ⊓ S.fee c b))) := by
  rw [map_neg, ← zero_sub, ← Arith.Bundle.budget_twist_left, Arith.Bundle.budget_zero,
    ← Arith.Bundle.integral_form, Arith.Bundle.form_twist]
  exact g.lower a b ha hab hb

private lemma block_loc {F : Type} [CommRing F] (i : s.ι)
    (e : wid s i a ≤ wid s i b) {j k}
    (h : (headM (R := F) s w b - headM (R := F) s w a) i k j ≠ 0) :
    k = j ∧ wid s i a ≤ j.val ∧ j.val ≤ wid s i b := by
  simp only [headM, Pi.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply] at h
  split_ifs at h <;> try simp at h
  all_goals subst k; exact ⟨rfl,by omega,by omega⟩

private lemma round_bd {d x u ε : ℝ} (hab : a ≤ b) (h : b - a ≤ d)
    (l : a - d ≤ x) (m : x ≤ b + d) (e : |u| * (d + d) ≤ ε) :
    u * a ⊔ u * b ≤ u * x + ε ∧ -(u * a ⊓ u * b) ≤ -(u * x) + ε := by
  have k (t : ℝ) (p : a ≤ t) (q : t ≤ b) : |u * t - u * x| ≤ ε := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _)).trans e
  have := abs_le.mp (k a le_rfl hab)
  have := abs_le.mp (k b hab le_rfl)
  exact ⟨sup_le (by linarith) (by linarith), neg_le.mp (le_inf (by linarith) (by linarith))⟩

private lemma chain {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w)
    (P : ℝ → ℝ → Prop)
    (atom : ∀ a b, 0 ≤ a → a ≤ b → b ≤ w → b - a ≤ d → P a b)
    (step : ∀ a b c, P a b → P b c → P a c) : P 0 w := by
  have k (n : ℕ) (x : ℝ) (p : 0 ≤ x) (q : x ≤ w) (r : x ≤ n * d) : P 0 x := by
    induction n generalizing x with
    | zero => push_cast at r; exact atom _ _ le_rfl p q (by linarith)
    | succ n ih =>
      push_cast at r
      rcases le_total x d with h|h
      · exact atom _ _ le_rfl p q (by linarith)
      · exact step _ (x - d) _ (ih _ (by linarith) (by linarith) (by linarith))
          (atom _ _ (by linarith) (by linarith) q (by linarith))
  obtain ⟨n,h⟩ := exists_nat_gt (w / d)
  exact k n w hw le_rfl ((div_lt_iff₀ hd).mp h).le

lemma rayTraced [RawAPI] (hw : 0 ≤ w) (g : (axes r w).Gauge S c (T).form) :
    Tracer.Traced r S.v (bin s w) (rayTrack S s w c) (asFrame T) := by
  intro F ε he P gen add
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => |c * S.δ i|)
  let d := ε / (|C| + 1) / 2
  have hd : 0 < d := by unfold d; positivity
  have bd (i) : |c * S.δ i| * (d + d) ≤ ε := calc
    _ ≤ (|C| + 1) * (d + d) :=
      mul_le_mul_of_nonneg_right ((hC i).trans (by linarith [le_abs_self C])) (by linarith)
    _ = ε := by
      have : |C| + 1 ≠ 0 := by positivity
      unfold d; field_simp; ring
  change P (aid (axes r w).E.gen)
  rw [← slice_full r (w := w)]
  apply chain hd hw (fun a b => P ((axes r w).slice a b)) _ (by
    intro a b e h k; simpa only [HB.slice, sub_add_sub_cancel] using add _ _ k h)
  intro a b ha hab hb h
  let m := headM (R := F) s w b - headM (R := F) s w a
  have eqn : r.map (bin s w) (bin s w) m = (axes r w).slice a b := by
    rw [HB.slice, head_eq r F, head_eq r F]
    exact (r.good F).sub paid_head.adm paid_head.adm
  rw [← eqn]
  refine gen ⟨m, paid_head.adm.sub paid_head.adm, S.fee c a ⊔ S.fee c b,
    -(S.fee c a ⊓ S.fee c b), ?_,
    by rw [eqn]; exact upper_slice r g ha hab hb,
    by rw [eqn]; exact lower_slice r g ha hab hb⟩
  intro u
  have ha' := (wid_tends s ha).eventually <|
    lt_mem_nhds (show a - d < a by linarith)
  have hb' := (wid_tends s (ha.trans hab)).eventually <|
    gt_mem_nhds (show b < b + d by linarith)
  filter_upwards [ha', hb', wid_le s hab] with i hi hi' hle j k hj
  obtain ⟨rfl,lo,up⟩ := block_loc i hle hj
  exact round_bd hab h
    (hi.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (Nat.cast_nonneg _)))
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr up) (Nat.cast_nonneg _)).trans hi'.le)
    (bd u)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
