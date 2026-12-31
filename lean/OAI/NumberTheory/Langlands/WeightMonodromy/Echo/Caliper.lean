module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Step
public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.Cascade
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Echo lattice and length losses

Interface for working numerically with Echo in voxels and geometric
cutting arguments. Does not require downstream use of emitter Actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open EN

/-- Calibrated echo calculus. -/
class Caliper (G : Geo finiteKit) : Prop extends API G, Cuts G where
  glb {R} [AddCommGroup R] (P Q : Echo G R) :
    ∃ M : Echo G R, (∀ Z, Z ≤ M ↔ Z ≤ P ∧ Z ≤ Q) ∧
      (P ⊔ Q).len + M.len = P.len + Q.len
  fits {R} [AddCommGroup R] {P : Echo G R} {A : Type} [AddCommGroup A] [Finite A]
    {p : R →+ A} : Function.Surjective p →
    (P.Fits p ↔ ∀ X (x : State G X) f, (∀ i, p (f i) = 0) → P.Reads x f)
  loss {R S} [AddCommGroup R] [AddCommGroup S] {P Q : Echo G R} (p : S →+ R) :
    P ≤ Q → P.len - (P.pull p).len ≤ Q.len - (Q.pull p).len

variable {G : Geo finiteKit} {R S : Type} [AddCommGroup R] [AddCommGroup S]
variable [Caliper G] {P Q : Echo G R}

instance : Lattice (Echo G R) where
  inf P Q := (Caliper.glb P Q).choose
  inf_le_left P Q := (((Caliper.glb P Q).choose_spec.1 _).mp le_rfl).1
  inf_le_right P Q := (((Caliper.glb P Q).choose_spec.1 _).mp le_rfl).2
  le_inf _ P Q h k := ((Caliper.glb P Q).choose_spec.1 _).mpr ⟨h,k⟩

instance : Ranked (Echo G R) where
  rk := len
  rk_strictMono := len_strictMono
  rk_sup_add_rk_inf P Q := (Caliper.glb P Q).choose_spec.2

lemma rk_eq (P : Echo G R) : rk P = P.len := rfl

lemma valuation (P Q : Echo G R) :
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  rk_sup_add_rk_inf P Q

lemma len_mono : Monotone (len : Echo G R → ℝ) := rk_mono

lemma len_nn (P : Echo G R) : 0 ≤ P.len :=
  len_bot.ge.trans (len_mono bot_le)

lemma len_eq_zero : P.len = 0 ↔ P = ⊥ :=
  ⟨fun e => (eq_of_le_len bot_le (e.trans len_bot.symm).le).symm, fun e => e ▸ len_bot⟩

lemma len_sup_le (P Q : Echo G R) : (P ⊔ Q).len ≤ P.len + Q.len :=
  (le_add_of_nonneg_right (len_nn _)).trans_eq (valuation P Q)

lemma len_pull_le (P : Echo G R) (p : S →+ R) : (P.pull p).len ≤ P.len := by
  have h := Caliper.loss p (show ⊥ ≤ P from bot_le)
  rwa [pull_bot, len_bot, len_bot, sub_self, sub_nonneg] at h

lemma len_pull_eq (P : Echo G R) {p : S →+ R} (hp : Function.Surjective p) :
    (P.pull p).len = P.len :=
  (P.display_rep.pull hp).details.lon_eq.symm

lemma gap_len (P Q : Echo G R) : gap P Q = (P ⊔ Q).len - Q.len :=
  gap_eq _ _

lemma gap_pull_le (P Q : Echo G R) (p : S →+ R) :
    gap (P.pull p) (Q.pull p) ≤ gap P Q := by
  rw [gap_len, gap_len, ← pull_sup]
  linarith [Caliper.loss p (show Q ≤ P ⊔ Q from le_sup_right)]

lemma pull_inf_le (P Q : Echo G R) (p : S →+ R) :
    (P ⊓ Q).pull p ≤ P.pull p ⊓ Q.pull p :=
  le_inf (pull_mono _ inf_le_left) (pull_mono _ inf_le_right)

/-- No loss on P. -/
def Full (P : Echo G R) (p : S →+ R) : Prop := (P.pull p).len = P.len

variable {p : S →+ R}

lemma Full.mono (h : Q.Full p) (le : P ≤ Q) : P.Full p :=
  le_antisymm (len_pull_le ..) (by
    have m := Caliper.loss p le
    rwa [h, sub_self, sub_nonpos] at m)

lemma Full.reflect (h : (P ⊔ Q).Full p) (le : P.pull p ≤ Q.pull p) : P ≤ Q := by
  apply sup_eq_right.mp
  exact (eq_of_le_len le_sup_right (by
    rw [← h, pull_sup, sup_eq_right.mpr le]; exact len_pull_le ..)).symm

lemma Full.inf (h : (P ⊔ Q).Full p) :
    (P ⊓ Q).pull p = P.pull p ⊓ Q.pull p := by
  apply eq_of_le_len (pull_inf_le ..)
  have h₁ : (P.pull p).len = P.len := h.mono le_sup_left
  have h₂ : (Q.pull p).len = Q.len := h.mono le_sup_right
  have h₃ : ((P ⊓ Q).pull p).len = (P ⊓ Q).len :=
    h.mono (inf_le_left.trans le_sup_left)
  have v := valuation (P.pull p) (Q.pull p)
  rw [← pull_sup, h, h₁, h₂] at v
  rw [h₃]
  linarith [valuation P Q]

lemma Full.trim {t : ℝ} (h : P.Full p) (ht : 0 ≤ t) :
    (P.trim t).pull p = (P.pull p).trim t := by
  apply eq_of_le_len (le_trim (pull_mono p (trim_le _ ht)) ((trim_bound _ ht).pull p))
  have m := Cuts.split (P.pull p) ht
  rw [pull_drop P p ht, h.mono ((facts P).drop_le ht), h] at m
  rw [h.mono (trim_le P ht)]
  linarith [Cuts.split P ht]

lemma pull_add (P : Echo G R) (f g : S →+ R) :
    P.pull (f + g) ≤ P.pull f ⊔ P.pull g :=
  fun _ _ _ h => Reads.add h.1 h.2

lemma pull_sub (P : Echo G R) (f g : S →+ R) :
    P.pull (f - g) ≤ P.pull f ⊔ P.pull g :=
  fun _ _ _ h => Reads.sub h.1 h.2

@[simp] lemma pull_zero (P : Echo G R) : P.pull (0 : S →+ R) = ⊥ :=
  bot_unique fun _ _ _ _ => P.reads_const _

lemma sup_len_indep (P Q : Echo G R) (f : S →+ R)
    (hp : P.Full f) (hq : Q.pull f = ⊥) :
    (P ⊔ Q).len = P.len + Q.len := by
  have hi := hp.mono (show P ⊓ Q ≤ P from inf_le_left)
  have hn := len_mono (pull_mono f (show P ⊓ Q ≤ Q from inf_le_right))
  rw [hi, hq, len_bot] at hn
  rw [← valuation, le_antisymm hn (len_nn _), add_zero]

/-- Direct sum of readings, certified by independent probes. -/
lemma len_finset_sup_pull {ι : Type*} (P : ι → Echo G R)
    (f : ι → (S →+ R)) (g : ι → (R →+ S))
    (h : ∀ i, (f i).comp (g i) = .id _)
    (h' : ∀ i j, i ≠ j → (f i).comp (g j) = 0)
    (s : Finset ι) :
    (s.sup fun i => (P i).pull (f i)).len = ∑ i ∈ s, (P i).len := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len_bot]
  | insert i s hi ih =>
    have fs : Function.Surjective (f i) :=
      fun y => ⟨g i y, DFunLike.congr_fun (h i) y⟩
    rw [Finset.sup_insert, sup_len_indep _ _ (g i), len_pull_eq _ fs, ih, Finset.sum_insert hi]
    · unfold Full
      rw [len_pull_eq _ fs, ← pull_comp, h, pull_id]
    · rw [pull_finset_sup]
      refine bot_unique (Finset.sup_le fun j hj => ?_)
      rw [← pull_comp, h' j i (by rintro rfl; contradiction), pull_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
