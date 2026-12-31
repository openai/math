module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paid
public import OAI.NumberTheory.Langlands.RatAPI
public import OAI.NumberTheory.Langlands.OC.RealizationBasic
public import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap

/-!
# Cash the finite fees as ordinary budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC Divisor Filter

variable {s : Scale} {F : LField}

def cheque (s) (f : Place F → ℝ) : Divisor s F :=
  ∑ᶠ v, single s v (f v)


lemma collect {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ S : Finset ι, ∀ i, i ∉ S → P i := by
  exact ⟨(eventually_cofinite.mp h).toFinset, by simp⟩

variable (s) {f : Place F → ℝ}

lemma cheque_eq (S : Finset (Place F)) (h : ∀ v, v ∉ S → f v = 0) :
    cheque s f = ∑ v ∈ S, single s v (f v) := by
  refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
  by_contra hn
  exact hv (by beta_reduce; rw [h v hn, single_zero])

lemma coeff_cheque (h : ∀ᶠ v in cofinite, f v = 0) (v) :
    (cheque s f).coeff v = f v := by
  classical
  obtain ⟨S,hS⟩ := collect h
  rw [cheque_eq s (insert v S)]
  · exact coeff_sum_single _ _ _ _ (by simp)
  exact fun x hx => hS x (fun hx' => hx (Finset.mem_insert_of_mem hx'))

lemma cheque_zero : cheque s (0 : Place F → ℝ) = 0 := by simp [cheque]

def roofSite : Place (⊥ : LField) := botPlace (.infinite (Classical.arbitrary _))

def roof (B : Base) : B.R.Place := B.place ⊥ roofSite

lemma cheque_arch (F : LField) (t : ℝ) :
    cheque s (archFee t) = (single s roofSite t).pull (bot_le (a := F)) := by
  rw [Divisor.pull, map_single, cheque_eq s (roofSite.over _)]
  · refine Finset.sum_congr rfl ?_
    rintro (v|v) hv
    · cases (Place.mem_over ..).mp hv
    rfl
  rintro (v|v) hv
  · rfl
  · exact (hv ((Place.mem_over ..).mpr (restrict_incl_bot _))).elim


variable {s} {X Y : Space s} {A : Mat X Y F}

lemma Paid.atMost (h : Paid A f) (v) : (A.atPlace v).AtMost (f v) :=
  fun t ht => (h.cost v t ht).mono fun i hi y x => (A.norm_atPlace v i y x).le.trans (hi y x)

lemma Paid.budget (h : Paid A f) : A.Budget (cheque s f) := by
  obtain ⟨S,hS⟩ := collect (h.fin.and h.finite)
  rw [cheque_eq s S fun v hv => (hS v hv).1]
  exact Mat.budget_sum_single h.grade S f (fun v _ => h.atMost v)
    (Eventually.of_forall fun i v hv => (hS v hv).2 i)

lemma Paid.null (h : Paid A 0) : A.Budget 0 := (cheque_zero s).symm ▸ h.budget

variable {B : Base} (r : Realization s B) (I J : Wire s) {M : Mat I.space J.space F}

lemma Paid.pay (h : Paid M f) :
    (r.obj I).Budget (r.obj J) (r.map I J M) (r.twist (cheque s f)) :=
  (r.good F).budget h.budget

lemma Paid.integral (h : Paid M 0) :
    (r.obj I).Integral (r.obj J) (r.map I J M) :=
  (r.good F).integral I J h.null

lemma Paid.arch {t} (h : Paid M (archFee t)) :
    (r.obj I).Budget (r.obj J) (r.map I J M) ((roof B).twist t) := by
  rw [roof, ← r.path, ← r.full.pull (bot_le (a := F)), ← cheque_arch]
  exact h.pay r I J


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
