module

public import OAI.Probability.Langlands.GridSpectrum.Prediction
public import OAI.Probability.Langlands.GridSpectrum
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Logic.Equiv.Fintype

/-!
# The core and label coordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum


abbrev Ω := Square ℝ
abbrev Inj := ℕ ↪ ℕ

variable {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma approx_perm (f : Inj) (n : ℕ) :
    ∃ p : Equiv.Perm ℕ, ∀ i, i ≤ n → p i = f i := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin (n+1) ↦ i.val) (f ∘ Fin.val) Fin.val_injective (f.injective.comp Fin.val_injective)
  exact ⟨p, fun i hi ↦ hp ⟨i, Nat.lt_succ_of_le hi⟩⟩

lemma Exchangeable.mp (he : Exchangeable μ) (f g : Inj) :
    MeasurePreserving (reindex f g) μ μ := by
  refine ⟨measurable_reindex _ _, ?_⟩
  choose p hp using approx_perm f
  choose q hq using approx_perm g
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (measurable_reindex _ _).aemeasurable F.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (f := fun n ↦ ∫ x : Ω, F (reindex (p n) (q n) x) ∂μ)
    (l := atTop) ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
      (fun n ↦ (F.continuous.measurable.comp (measurable_reindex _ _)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ F.norm_coe_le_norm _) ?_
    apply Eventually.of_forall
    intro x
    apply F.continuous.tendsto _ |>.comp
    simp only [tendsto_pi_nhds, reindex]
    intro i j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with n hi hj
    rw [hp _ _ hi, hq _ _ hj]
  · apply tendsto_const_nhds.congr
    intro n
    rw [← integral_map (measurable_reindex _ _).aemeasurable F.continuous.aestronglyMeasurable, he]

def pos : Inj := ⟨fun i ↦ 2*i, by intro a b h; simp only at h; omega⟩
def neg : Inj := ⟨fun i ↦ 2*i+1, by intro a b h; simp only at h; omega⟩

lemma pos_ne_neg (i j : ℕ) : pos i ≠ neg j := by
  change 2*i ≠ 2*j+1
  omega

def half (i : ℕ) : ℕ := neg (pos i)

def fold (i : ℕ) : Inj where
  toFun k := if k = pos i then pos i else half k
  inj' := by
    intro k l h
    simp only at h
    split_ifs at h
    · exact by omega
    · exact (pos_ne_neg _ _ h).elim
    · exact (pos_ne_neg _ _ h.symm).elim
    · exact pos.injective (neg.injective h)

lemma fold_self (i : ℕ) : fold i (pos i) = pos i := ite_eq_left rfl
lemma fold_other {i k : ℕ} (h : k ≠ pos i) : fold i k = half k := ite_eq_right h
lemma fold_neg (i k : ℕ) : fold i (neg k) = half (neg k) := fold_other (pos_ne_neg _ _).symm

def wash : Inj where
  toFun k := if k%4 = 1 then k else 4*k+3
  inj' := by
    intro k l h
    simp only at h
    split_ifs at h <;> omega

lemma wash_half (k : ℕ) : wash (half k) = half k :=
  ite_eq_left (by change (2*(2*k)+1)%4 = 1; omega)

lemma wash_mem (k : ℕ) : ∃ l, wash k = neg l := by
  change ∃ l, (if k%4 = 1 then k else 4*k+3) = 2*l+1
  by_cases h : k%4 = 1
  · exact ⟨k/2, by rw [ite_eq_left h]; omega⟩
  · exact ⟨2*k+1, by rw [ite_eq_right h]; omega⟩

def liftInj (f : Inj) : Inj where
  toFun k := if k%2 = 0 then 2*f (k/2) else k
  inj' := by
    intro k l h
    simp only at h
    split_ifs at h
    · have : k/2 = l/2 := f.injective (by omega)
      omega
    all_goals omega

@[simp] lemma lift_pos (f : Inj) (k : ℕ) : liftInj f (pos k) = pos (f k) := by
  change (if (2*k)%2 = 0 then 2*f (2*k/2) else 2*k) = 2*f k
  simp
@[simp] lemma lift_neg (f : Inj) (k : ℕ) : liftInj f (neg k) = neg k :=
  ite_eq_right (by change ¬(2*k+1)%2 = 0; omega)

def move (f g : Inj) : Ω → Ω := reindex (liftInj f) (liftInj g)

lemma Exchangeable.move_mp (he : Exchangeable μ) (f g : Inj) :
    MeasurePreserving (move f g) μ μ := he.mp _ _

abbrev Label := ℕ → ℝ
abbrev AB := ℕ ⊕ ℕ

def core : Ω → Ω := reindex neg neg
def sample : Ω → Ω := reindex pos pos
def X (i : ℕ) (s : Ω) : Label := fun k ↦ s (pos i) (half k)
def Y (j : ℕ) (s : Ω) : Label := fun k ↦ s (half k) (pos j)
def entry (i j : ℕ) (s : Ω) := s (pos i) (pos j)
def ctx (i j : ℕ) (s : Ω) := (core s, X i s, Y j s)

def lbl (a : AB) : Ω → Label := Sum.elim X Y a

@[fun_prop] lemma mcore : Measurable core := measurable_reindex _ _
@[fun_prop] lemma msample : Measurable sample := measurable_reindex _ _
@[fun_prop] lemma mX (i : ℕ) : Measurable (X i) := by unfold X; fun_prop
@[fun_prop] lemma mY (j : ℕ) : Measurable (Y j) := by unfold Y; fun_prop
@[fun_prop] lemma mentry (i j : ℕ) : Measurable (entry i j) := by unfold entry; fun_prop
@[fun_prop] lemma mctx (i j : ℕ) : Measurable (ctx i j) := by unfold ctx; fun_prop
@[fun_prop] lemma mlbl (a : AB) : Measurable (lbl a) := by
  cases a with
  | inl i => exact mX _
  | inr j => exact mY _

section
variable (f g : Inj) (s : Ω)
@[simp] lemma move_core : core (move f g s) = core s := by
  ext; simp [move, core, reindex]
@[simp] lemma move_X (i : ℕ) : X i (move f g s) = X (f i) s := by
  ext; simp [move, X, reindex, half]
@[simp] lemma move_Y (j : ℕ) : Y j (move f g s) = Y (g j) s := by
  ext; simp [move, Y, reindex, half]
@[simp] lemma move_ctx (i j : ℕ) : ctx i j (move f g s) = ctx (f i) (g j) s := by
  simp [ctx]
@[simp] lemma move_entry (i j : ℕ) : entry i j (move f g s) = entry (f i) (g j) s := by
  simp [move, entry, reindex]
end

abbrev obs {Z : Type*} [mZ : MeasurableSpace Z] (c : Ω → Z) := mZ.comap c

def skip (i j : ℕ) : Ω → Ω := reindex (fold i) (fold j)

lemma skip_cell (i j k l : ℕ) (h : ¬ (k = pos i ∧ l = pos j)) :
    Measurable[obs (ctx i j)] (fun s ↦ skip i j s k l) := by
  simp only [skip, reindex]
  by_cases hk : k = pos i
  · simp_rw [hk, fold_self, fold_other (show l ≠ pos j from fun e ↦ h ⟨hk,e⟩)]
    exact (measurable_pi_apply l).comp (see (ctx i j)).snd.fst
  simp_rw [fold_other hk]
  by_cases hl : l = pos j
  · simp_rw [hl, fold_self]
    exact (measurable_pi_apply k).comp (see (ctx i j)).snd.snd
  simp_rw [fold_other hl]
  exact (measurable_pi_apply (pos l)).comp
    ((measurable_pi_apply (pos k)).comp (see (ctx i j)).fst)

lemma see_pi {A I B : Type*} {m : MeasurableSpace A} [MeasurableSpace B] {f : A → I → B}
    (h : ∀ i, Measurable[m] (fun a ↦ f a i)) : Measurable[m] f := Measurable.of_eval (f := f) h

lemma skip_ctx (i j k l : ℕ) :
    Measurable[obs (ctx i j)] (fun s ↦ ctx k l (skip i j s)) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact see_pi fun a ↦ see_pi fun b ↦
      skip_cell _ _ _ _ (fun h ↦ pos_ne_neg _ _ h.1.symm)
  · exact see_pi fun a ↦ skip_cell _ _ _ _ (fun h ↦ pos_ne_neg _ _ h.2.symm)
  · exact see_pi fun a ↦ skip_cell _ _ _ _ (fun h ↦ pos_ne_neg _ _ h.1.symm)

lemma skip_entry (i j k l : ℕ) (h : (k,l) ≠ (i,j)) :
    Measurable[obs (ctx i j)] (fun s ↦ entry k l (skip i j s)) :=
  skip_cell _ _ _ _ (fun e ↦ h (Prod.ext (pos.injective e.1) (pos.injective e.2)))

lemma Exchangeable.skip_contract (he : Exchangeable μ) (i j : ℕ) :
    Contract μ (ctx i j) (entry i j) (skip i j) := by
  refine ⟨he.mp _ _, ?_, skip_ctx ..⟩
  ext; simp [skip, reindex, entry, fold_self]

lemma see_core (a b : ℕ) : Measurable[obs core] (fun s ↦ s (neg a) (neg b)) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (see core))

lemma see_left (i k l : ℕ) (h : k ≠ pos i) :
    Measurable[obs core] (fun s ↦ s (fold i k) (wash l)) := by
  obtain ⟨b, e⟩ := wash_mem l
  simp_rw [e, fold_other h]
  exact see_core _ _

lemma see_right (j k l : ℕ) (h : l ≠ pos j) :
    Measurable[obs core] (fun s ↦ s (wash k) (fold j l)) := by
  obtain ⟨a, e⟩ := wash_mem k
  simp_rw [e, fold_other h]
  exact see_core _ _

lemma Exchangeable.contract_label (he : Exchangeable μ) (a : AB) :
    ∃ T, Contract μ core (lbl a) T ∧ ∀ b ≠ a, Measurable[obs core] (lbl b ∘ T) := by
  cases a with
  | inl i =>
    refine ⟨reindex (fold i) wash, ⟨he.mp _ _, ?_, ?_⟩, ?_⟩
    · ext; simp [lbl, X, reindex, fold_self, wash_half]
    · exact see_pi fun k ↦ see_pi fun l ↦
        see_left _ _ _ (pos_ne_neg _ _).symm
    · rintro (k|l) h
      · exact see_pi fun _ ↦ see_left _ _ _
          (fun e ↦ h (congrArg _ (pos.injective e)))
      · exact see_pi fun _ ↦ see_left _ _ _ (pos_ne_neg _ _).symm
  | inr j =>
    refine ⟨reindex wash (fold j), ⟨he.mp _ _, ?_, ?_⟩, ?_⟩
    · ext; simp [lbl, Y, reindex, fold_self, wash_half]
    · exact see_pi fun k ↦ see_pi fun l ↦
        see_right _ _ _ (pos_ne_neg _ _).symm
    · rintro (k|l) h
      · exact see_pi fun _ ↦ see_right _ _ _ (pos_ne_neg _ _).symm
      · exact see_pi fun _ ↦ see_right _ _ _
          (fun e ↦ h (congrArg _ (pos.injective e)))

end OAI.Probability.Langlands.GridSpectrum
