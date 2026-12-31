module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectScale
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.TensorSbBasic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Scaling step credit
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)] [Serre.Available.{0}]

variable {X X' Y Y' : (U.ranked A).cat} {V W : Sb (X ⊗ₒ Y)} {e d : ℝ}

variable (U A X Y)

lemma rep_left (w : ∀ i, Sb (Y.rep i)) :
    (U.ranked A).sub (X ⊗ₒ Y) (fun i => (tLeft (X.rep i)).sub (w i)) =
      (tLeft X).sub ((U.ranked A).sub Y w) := by
  simpa only [ULPlan.sub_top, Sb.top_tensor] using! (U.ranked A).sub_tensor X Y (fun _ => ⊤) w

lemma rep_right (w : ∀ i, Sb (X.rep i)) :
    (U.ranked A).sub (X ⊗ₒ Y) (fun i => (tRight (Y.rep i)).sub (w i)) =
      (tRight Y).sub ((U.ranked A).sub X w) := by
  simpa only [ULPlan.sub_top, Sb.tensor_top] using! (U.ranked A).sub_tensor X Y w (fun _ => ⊤)

lemma rep_padL (D : (U.ranked A).cat) (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    (U.ranked A).sub ((D ⊗ₒ X) ⊗ₒ Y) (fun i => padL (D.rep i) (w i)) =
      padL D ((U.ranked A).sub (X ⊗ₒ Y) w) := by
  rw [padL, ← rep_left, ← (U.ranked A).map_tAssoc_hom, ← ULPlan.sub_pull]
  rfl

lemma rep_padR (D : (U.ranked A).cat) (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    (U.ranked A).sub (X ⊗ₒ Y ⊗ₒ D) (fun i => padR (D.rep i) (w i)) =
      padR D ((U.ranked A).sub (X ⊗ₒ Y) w) := by
  rw [padR, ← rep_right, ← (U.ranked A).map_tAssoc_hom, ← ULPlan.sub_push]
  rfl

variable {U A X Y} {D : (U.ranked A).cat}

namespace stepBank

omit [Serre.Available] in
private lemma room {m : ℝ} (h : m * d < e) : ∃ t > d, m * t < e :=
  let h' : ∀ᶠ x in 𝓝[>] d, d < x ∧ m * x < e :=
    Eventually.and self_mem_nhdsWithin
      ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id)).eventually
        (gt_mem_nhds h))
  h'.exists

lemma left (h : stepBank U A W e) (D : (U.ranked A).cat) :
    stepBank U A (padL D W) (len _ D * e) := by
  obtain ⟨w, rfl⟩ := (U.ranked A).sub_surjective _ W
  rw [← rep_padL]
  apply of_rep
  intro r lt
  obtain ⟨t, et, tr⟩ := room lt
  filter_upwards [h w rfl t et, ((U.ranked_transfers A D).mul_const t).eventually_le_const tr]
    with i ok le
  exact (ok.left _).mono le

lemma right (h : stepBank U A W e) (D : (U.ranked A).cat) :
    stepBank U A (padR D W) (len _ D * e) := by
  have eq := right_swap D ((tBraid X Y).hom.push W)
  rw [← Mor.seq_push, tSymmetry, Mor.aid_push] at eq
  rw [eq]
  exact (h.swap.left D).swap.push _ _

variable [∀ i, AllLengths (A i)]

lemma left_iff (pos : 0 < len _ D) :
    stepBank U A (padL D W) (len _ D * e) ↔ stepBank U A W e := by
  refine ⟨fun h => ?_, fun h => h.left _⟩
  intro w hw r lt
  obtain ⟨t, et, tr⟩ := exists_between (mul_lt_mul_of_pos_left lt pos)
  have b : ∀ᶠ i in U.f, RectApprox (padL (D.rep i) (w i)) t :=
    h _ (by rw [rep_padL, hw]) _ et
  have T := U.ranked_transfers A D
  filter_upwards [b, T.eventually_const_lt pos, (T.mul_const r).eventually_const_le tr]
    with i ok pos' le
  exact (RectApprox.left_iff pos').mp (ok.mono le)

lemma right_iff (pos : 0 < len _ D) :
    stepBank U A (padR D W) (len _ D * e) ↔ stepBank U A W e := by
  refine ⟨fun h => ?_, fun h => h.right _⟩
  have v : stepBank U A ((tBraid X Y).hom.push W) e := by
    rw [← left_iff pos, left_swap]
    exact h.swap.pull _ _
  have k := v.swap
  rwa [← Mor.seq_push, tSymmetry, Mor.aid_push] at k

lemma of_approx (h : RectApprox W e) : stepBank U A W e := by
  apply tight
  intro r lt
  obtain ⟨L, R, l, r', V, rect, dist⟩ := h r lt
  rw [← left_iff (l ▸ one_pos : 0 < len _ L),
      ← right_iff (r' ▸ one_pos : 0 < len _ R), l, r', one_mul, one_mul]
  rw [← Sb.dist_eq] at dist
  simpa using (of_rect rect).change dist

end stepBank

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
