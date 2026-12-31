module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Digits
public import OAI.NumberTheory.Langlands.AR.Maps

/-!
# Adding digit stripes

Generic lemmas for any regular Desk with digit laws. Window
specializations of digit ranges preserve the required joins. For
adding independent stripes we record a criterion for strictness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open Fold Thick
open scoped Ac

namespace Stripe

variable {V : Type} {n : V → ℝ} {R : AR n} {K : GField} {p : Nat.Primes} {d : Desk R}
    (h : d.DigitsLaw K p) (D : ℝ)
    {δ ε : Digits}

include h

lemma cold (q) : d.digit K p D q 0 = ⊥ := by
  apply Eq.symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [Sb.rk_bot]
  change (len _).sb _ ≤ _
  simp [h.len_digit]

lemma le {U} :
    d.digits K p D δ ≤ U ↔ ∀ q, d.digit K p D q (δ q) ≤ U := by
  rw [Desk.digits, Finset.sup_le_iff]
  constructor
  · intro k q
    by_cases e : δ q = 0
    · rw [e,cold h]; exact bot_le
    exact k q (Finsupp.mem_support_iff.mpr e)
  · exact fun k q _ => k q

lemma arm (δ) (q) :
    d.digit K p D q (δ q) ≤ d.digits K p D δ :=
  (le h D).mp le_rfl q

lemma mono (k : δ ≤ ε) :
    d.digits K p D δ ≤ d.digits K p D ε :=
  (le h D).mpr fun q => (h.mono_digit D q (k q)).trans (arm h D ε q)

lemma sup (δ ε) :
    d.digits K p D (δ ⊔ ε) = d.digits K p D δ ⊔ d.digits K p D ε := by
  apply le_antisymm _ (sup_le (mono h D le_sup_left) (mono h D le_sup_right))
  refine (le h D).mpr fun q => ?_
  rw [Finsupp.sup_apply,(h.mono_digit D q).map_sup]
  exact sup_le_sup (arm h ..) (arm h ..)

lemma single (q w) : d.digits K p D (.single q w) = d.digit K p D q w := by
  apply le_antisymm
  · refine (le h D).mpr fun r => ?_
    by_cases e : r = q
    · subst r; simp
    · rw [Finsupp.single_eq_of_ne e,cold h]; exact bot_le
  · simpa using arm h D (.single q w) q

lemma project {D'} (k : Desk.Cut D D' δ) (ε) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digits K p D (ε + δ)) =
      d.digits K p D' ε := by
  apply eq_of_forall_ge_iff
  intro u
  rw [Mor.push_le_iff, le h, le h]
  exact forall_congr' fun q => by rw [← Mor.push_le_iff,h.proj_digit k,Finsupp.add_apply,
    add_sub_cancel_right]

variable (hf : R.Flat) (v : V)
include hf
omit h in
lemma neutral (δ) : R.d _ (d.digits K p D δ) = 0 := by
  unfold Desk.digits
  refine Finset.sup_induction (p := fun u => R.d _ u = 0) (R.d_bot _)
    (fun _ i _ j => hf.d_sup_zero i j) ?_
  · intro q _
    rw [Desk.digit,Mor.push_top]
    exact hf.d_range _

lemma add (δ ε) :
    R.sp v (d.digits K p D (δ ⊔ ε)) =
      R.sp v (d.digits K p D δ) ⊔ R.sp v (d.digits K p D ε) := by
  rw [sup h]
  exact funext fun _ => funext fun _ =>
    hf.sp_sup_zero (neutral D hf _) (neutral D hf _) _ _ _

lemma cut {D'} (k : Desk.Cut D D' δ) (ε) (a b) :
    (((R.win v).map (d.proj K p D D' δ)).seg a b).push (R.sp v (d.digits K p D (ε + δ)) a b) =
      R.sp v (d.digits K p D' ε) a b := by
  rw [← project h D k]
  exact (hf.sp_push_zero _ (neutral D hf _) ..).symm

end Stripe

variable {C : Ac} [Abel C] [Measured C]

lemma independent {A B : C} (f : Mor A B) {U V : Sb A}
    (full : rk (f.push U) = rk U) (kill : f.push V = ⊥) :
    U ⊓ V = ⊥ := by
  have z : V ≤ f.ker := (Mor.push_le_iff ..).mp kill.le
  have e : U ⊓ f.ker = ⊥ := by
    apply Eq.symm
    refine eq_of_le_of_rk_ge bot_le ?_
    have h : rk (f.push U) + rk (U ⊓ f.ker) = rk U := Length.sb_push_add ..
    rw [Sb.rk_bot]; linarith
  exact bot_unique ((inf_le_inf le_rfl z).trans_eq e)

/-- Strictness by subcondition, push, and lengths. -/
lemma forced_strict {X : Win C} (w : Win.Exact X) {S : Win.Track X} {r}
    (m : Win.IsSub X S)
    (p : ∀ a b c, a ≤ b → b ≤ c → (X.ch a c b c).push (S a c) = S b c)
    (l : ∀ a b, a ≤ b → (len C).sb (S a b) = (b-a)*r) :
    Win.Strict X S r := by
  refine ⟨m,?_,fun f g => p _ _ _ f g,fun f => l _ _ f⟩
  intro a b c h k
  apply Eq.symm
  refine eq_of_le_of_rk_ge ((Mor.push_le_iff ..).mp (m le_rfl k)) ?_
  have z := w.cut h k
  rw [Sb.rk_eq,Sb.rk_eq, ← (len C).sb_push_monic z.monic ((X.ch ..).pull _), Mor.push_pull,
    z.exact.range, l _ _ h]
  have e := (len C).sb_push_add (X.ch a c b c) (S a c)
  rw [p a b c h k,l _ _ k,l _ _ (h.trans k)] at e
  linarith

lemma strict_union {X : Win C} (w : Win.Exact X) {S T : Win.Track X} {r s}
    (h : Win.Strict X S r) (k : Win.Strict X T s)
    (e : ∀ a b, a ≤ b → S a b ⊓ T a b = ⊥) :
    Win.Strict X (S ⊔ T) (r+s) := by
  apply forced_strict w
  · intro a b c d f g
    simp only [Pi.sup_apply, Mor.push_sup]
    exact sup_le_sup (h.isSub f g) (k.isSub f g)
  · intro a b c f g
    simp only [Pi.sup_apply, Mor.push_sup, h.push f g, k.push f g]
  · intro a b f
    simpa only [Pi.sup_apply,mul_add,e a b f,Length.sb_bot,add_zero,h.len f,k.len f] using
      (len C).modular (S a b) (T a b)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
