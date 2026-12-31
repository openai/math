module

public import OAI.NumberTheory.Langlands.TrimUltra
public import OAI.NumberTheory.Langlands.UltraDual
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UFrame.Diagonal

/-!
# Closed tests and common refinements
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C D E : I → Ac.{v}}
  [∀ i, Abel (C i)] [∀ i, Abel (D i)] [∀ i, Abel (E i)]
  {P : ULPlan U C} {Q : ULPlan U D} {T : ULPlan U E}
  [Serre.Available.{max u v}]
  (X : P.cat) (Y : Q.cat) (Z : T.cat)
  (R : ∀ i, RAM (Sb (X.rep i)) (Sb (Y.rep i)) (Sb (Z.rep i)))


open scoped ENNReal Topology

variable [U.CI]

namespace RAM

omit [U.CI] in
/-- Errors tend to zero along a diagonal `m`. -/
private theorem diag_le (a b : ∀ i, Sb (X.rep i)) {e : ℕ → ℝ≥0∞} {m : I → ℕ}
    (he : Tendsto e atTop (𝓝 0)) (hm : Tendsto m U.f atTop)
    (h : ∀ᶠ i in U.f, (P.weight i).eGap (a i) (b i) < e (m i)) :
    P.sub X a ≤ P.sub X b :=
  (P.sub_le_iff ..).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (he.comp hm) (Eventually.of_forall fun _ => bot_le)
      (h.mono fun _ hi => hi.le))

/-- The successful rectangle tests are closed: if a rectangle can be
made successful with arbitrarily small errors then it already succeeds. -/
theorem ultra_closed (x y z)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b c, (ultra X Y Z R).rel a b c ∧
      (elen _).eGap x a < ε ∧ (elen _).eGap y b < ε ∧ (elen _).eGap c z < ε) :
    (ultra X Y Z R).rel x y z := by
  obtain ⟨x, rfl⟩ := P.sub_surjective X x
  obtain ⟨y, rfl⟩ := Q.sub_surjective Y y
  obtain ⟨z, rfl⟩ := T.sub_surjective Z z
  obtain ⟨e, -, he, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 by simp)
  have app (n : ℕ) :
      ∃ (a : ∀ i, Sb (X.rep i)) (b : ∀ i, Sb (Y.rep i)) (c : ∀ i, Sb (Z.rep i)),
        (∀ i, (R i).rel (a i) (b i) (c i)) ∧
        ∀ᶠ i in U.f, (P.weight i).eGap (x i) (a i) < e n ∧
          (Q.weight i).eGap (y i) (b i) < e n ∧ (T.weight i).eGap (c i) (z i) < e n := by
    obtain ⟨_, _, _, hr, hx, hy, hz⟩ := h _ (he n).1
    obtain ⟨a, b, c, rfl, rfl, rfl, Hr⟩ := ultra_rel_lift _ _ _ _ hr
    exact ⟨a, b, c, Hr, ((P.transfers.eGap X x a).eventually (gt_mem_nhds hx)).and <|
      ((Q.transfers.eGap Y y b).eventually (gt_mem_nhds hy)).and
        ((T.transfers.eGap Z c z).eventually (gt_mem_nhds hz))⟩
  choose a b c hr he' using app
  obtain ⟨m, hm, hm'⟩ := U.diagonal he'
  exact ⟨fun i => a (m i) i, fun i => b (m i) i, fun i => c (m i) i,
    diag_le X _ _ ht hm (hm'.mono fun _ hi => (hi _ le_rfl).1),
    diag_le Y _ _ ht hm (hm'.mono fun _ hi => (hi _ le_rfl).2.1),
    diag_le Z _ _ ht hm (hm'.mono fun _ hi => (hi _ le_rfl).2.2), fun i => hr _ _⟩

/-- The successful rectangle tests are closed: if a rectangle can be
made successful with arbitrarily small errors then it already succeeds. -/
theorem ultraDual_closed (R : ∀ i, RAM (Sb (X.rep i))ᵒᵈ (Sb (Y.rep i))ᵒᵈ (Sb (Z.rep i))ᵒᵈ)
    (x : Sb X) (y : Sb Y) (z : Sb Z)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b c, (ultraDual X Y Z R).rel a b c ∧
      (elen _).eGap a x < ε ∧ (elen _).eGap b y < ε ∧ (elen _).eGap z c < ε) :
    (ultraDual X Y Z R).rel x y z := by
  obtain ⟨x, rfl⟩ := P.sub_surjective X x
  obtain ⟨y, rfl⟩ := Q.sub_surjective Y y
  obtain ⟨z, rfl⟩ := T.sub_surjective Z z
  obtain ⟨e, -, he, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 by simp)
  have app (n : ℕ) :
      ∃ (a : ∀ i, Sb (X.rep i)) (b : ∀ i, Sb (Y.rep i)) (c : ∀ i, Sb (Z.rep i)),
        (∀ i, (R i).rel (a i) (b i) (c i)) ∧
        ∀ᶠ i in U.f, (P.weight i).eGap (a i) (x i) < e n ∧
          (Q.weight i).eGap (b i) (y i) < e n ∧ (T.weight i).eGap (z i) (c i) < e n := by
    obtain ⟨_, _, _, hr, hx, hy, hz⟩ := h _ (he n).1
    obtain ⟨a, b, c, rfl, rfl, rfl, Hr⟩ := ultraDual_rel_lift _ _ _ _ hr
    exact ⟨a, b, c, Hr, ((P.transfers.eGap X a x).eventually (gt_mem_nhds hx)).and <|
      ((Q.transfers.eGap Y b y).eventually (gt_mem_nhds hy)).and
        ((T.transfers.eGap Z z c).eventually (gt_mem_nhds hz))⟩
  choose a b c hr he' using app
  obtain ⟨m, hm, hm'⟩ := U.diagonal he'
  exact ⟨fun i => a (m i) i, fun i => b (m i) i, fun i => c (m i) i,
    diag_le X _ _ ht hm (hm'.mono fun _ hi => (hi _ le_rfl).1),
    diag_le Y _ _ ht hm (hm'.mono fun _ hi => (hi _ le_rfl).2.1),
    diag_le Z _ _ ht hm (hm'.mono fun _ hi => (hi _ le_rfl).2.2), fun i => hr _ _⟩

end RAM

variable (P)

/-- Common refinement of representatives for countably many tests: a
single trimmed representative of the cut, eventually below each test input. -/
theorem ULPlan.trim_below (X : P.cat)
    (a : ∀ i, Sb (X.rep i)) {J : Type*} [Countable J] (b : J → ∀ i, Sb (X.rep i))
    (hb : ∀ j, P.sub X a ≤ P.sub X (b j)) :
    ∃ c, c ≤ a ∧ P.sub X c = P.sub X a ∧ ∀ j, ∀ᶠ i in U.f, c i ≤ b j i := by
  cases isEmpty_or_nonempty J
  · exact ⟨a, le_rfl, rfl, isEmptyElim⟩
  obtain ⟨j, hj⟩ := exists_surjective_nat J
  have app (n : ℕ) :
      ∃ c, c ≤ a ∧ P.sub X a ≤ P.sub X c ∧ ∀ k < n, c ≤ b (j k) := by
    induction n with
    | zero => exact ⟨a, le_rfl, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, hs, hcb⟩ := ih
      refine ⟨c ⊓ b (j n), inf_le_left.trans hc,
        le_trans ?_ (P.sub_inf X c (b (j n))).ge, fun k hk => ?_⟩
      · exact le_inf hs (hb _)
      · rcases (Nat.lt_succ_iff_lt_or_eq.mp hk) with h | rfl
        · exact inf_le_left.trans (hcb k h)
        · exact inf_le_right
  choose c hc hs hcb using app
  obtain ⟨e, -, he, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 by simp)
  have hw (n) : ∀ᶠ i in U.f, (P.weight i).eGap (a i) (c n i) < e n :=
    ((P.sub_le_iff ..).mp (hs n)).eventually (gt_mem_nhds (he n).1)
  obtain ⟨m, hm, hm'⟩ := U.diagonal hw
  have hca : (fun i => c (m i) i) ≤ a := fun i => hc _ _
  refine ⟨_, hca, le_antisymm (P.sub_mono X hca)
    (RAM.diag_le X _ _ ht hm (hm'.mono fun _ hi => hi _ le_rfl)), fun j' => ?_⟩
  obtain ⟨k, rfl⟩ := hj j'
  exact (hm.eventually (eventually_gt_atTop k)).mono fun _ hi => hcb _ _ hi _

/-- Common refinement of representatives for countably many tests: a
single trimmed representative of the cut, eventually above each test input. -/
theorem ULPlan.trim_above (X : P.cat)
    (a : ∀ i, Sb (X.rep i)) {J : Type*} [Countable J] (b : J → ∀ i, Sb (X.rep i))
    (hb : ∀ j, P.sub X a ≥ P.sub X (b j)) :
    ∃ c, c ≥ a ∧ P.sub X c = P.sub X a ∧ ∀ j, ∀ᶠ i in U.f, c i ≥ b j i := by
  cases isEmpty_or_nonempty J
  · exact ⟨a, le_rfl, rfl, isEmptyElim⟩
  obtain ⟨j, hj⟩ := exists_surjective_nat J
  have app (n : ℕ) :
      ∃ c, c ≥ a ∧ P.sub X a ≥ P.sub X c ∧ ∀ k < n, c ≥ b (j k) := by
    induction n with
    | zero => exact ⟨a, le_rfl, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, hs, hcb⟩ := ih
      refine ⟨c ⊔ b (j n), le_trans hc le_sup_left,
        le_trans (P.sub_sup X c (b (j n))).le ?_, fun k hk => ?_⟩
      · exact sup_le hs (hb _)
      · rcases (Nat.lt_succ_iff_lt_or_eq.mp hk) with h | rfl
        · exact le_trans (hcb k h) le_sup_left
        · exact le_sup_right
  choose c hc hs hcb using app
  obtain ⟨e, -, he, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 by simp)
  have hw (n) : ∀ᶠ i in U.f, (P.weight i).eGap (c n i) (a i) < e n :=
    ((P.sub_le_iff ..).mp (hs n)).eventually (gt_mem_nhds (he n).1)
  obtain ⟨m, hm, hm'⟩ := U.diagonal hw
  have hca : (fun i => c (m i) i) ≥ a := fun i => hc _ _
  refine ⟨_, hca, ge_antisymm (P.sub_mono X hca)
    (RAM.diag_le X _ _ ht hm (hm'.mono fun _ hi => hi _ le_rfl)), fun j' => ?_⟩
  obtain ⟨k, rfl⟩ := hj j'
  exact (hm.eventually (eventually_gt_atTop k)).mono fun _ hi => hcb _ _ hi _

end OAI.NumberTheory.Langlands
