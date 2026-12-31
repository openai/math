module

public import OAI.NumberTheory.Langlands.OC.Integral
public import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Clearing a denominator for an admissible matrix

For a budget m dominating a single finite t [v] ≥ 0, we can simultaneously
obtain depth t on the denominator, as well as sharp bounds at infinity
(by the degree of m). For a slightly relaxed bound at infinity, after
truncating the denominator these are all-index bounds.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

open _root_.NumberField

variable {s : Scale} {F : LField}

namespace Divisor

open Langlands

def horizon (s : Scale) (F : LField) (t : ℝ) : Divisor s F :=
  ∑ v : InfinitePlace F, single s v t

lemma deg_horizon (s : Scale) (F : LField) (t : ℝ) : (horizon s F t).deg = t := by
  simp only [horizon, deg_sum, deg_single, ← Finset.sum_mul, Place.sum_weight_infinite, one_mul]

lemma horizon_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ horizon s F t :=
  Finset.sum_nonneg (by simpa)

lemma coeff_horizon (s : Scale) (t : ℝ) (v : InfinitePlace F) :
    (horizon s F t).coeff v = t := by
  rw [horizon, coeff_sum, Finset.sum_eq_single_of_mem v (Finset.mem_univ _) _, coeff_single]
  intro w _ hn
  apply coeff_single_ne
  intro he
  exact hn (Place.infinite.inj he.symm)

lemma horizon_rep (s : Scale) (F : LField) (t : ℝ) :
    ∃ d, Rep (horizon s F t) d ∧ ∀ i (v : FinPlace F), d i v = 0 := by
  refine ⟨_, rep_sum _ (fun v _ ↦ rep_single s v.toPlace t), fun i v ↦ ?_⟩
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ singleRaw_there _ _ _ _ _ (by nofun)

end Divisor

namespace Mat

open Divisor

variable {X Y : Space s} {M : Mat X Y F} {m : Divisor s F}

lemma Under.budget {b} (h : M.Under b) : M.Budget (horizon s F b) := by
  obtain ⟨d,r,q⟩ := horizon_rep s F b
  refine budget_of_arch h.grade r ?_ (.of_forall fun i v y x ↦ ?_)
  · intro v
    rw [coeff_horizon]
    refine fun c hc ↦ .of_forall fun i y x ↦ ?_
    rw [norm_atPlace]
    exact (h.mono hc.le).infinite i v y x
  · simpa [q i v] using h.finite i v y x

lemma Integral.admissible (h : M.Integral) : M.Admissible :=
  h.elim fun _ k ↦ k.budget.admissible

private lemma atArch {t b} (hm : M.Budget (horizon s F t)) (hb : t < b) :
    ∀ᶠ i in s.U, ∀ (w : InfinitePlace F) y x, w (M i y x) ≤ Real.exp (b * s.K i) := by
  rw [eventually_all]
  intro w
  have h := hm.atMost w
  rw [coeff_horizon] at h
  filter_upwards [h b hb] with i hi y x
  have := hi y x
  rw [norm_atPlace] at this
  exact this

lemma Budget.clear [AdeleBoxBound] (h : M.Budget m)
    (v : FinPlace F) {t : ℝ} (ht : 0 ≤ t) (hle : single s v.toPlace t ≤ m) :
    ∃ a : s.ι → F, (∀ i, a i ≠ 0) ∧ (scalar a).Budget (horizon s F m.deg - m) ∧
    ∀ b : ℝ, m.deg < b → ∃ z : s.ι → F, (∀ᶠ i in s.U, a i = z i) ∧
      (scalar z).Under b ∧ (z • M).Under b ∧
      (∀ i, v.toPlace.abv (z i) ≤ Real.exp (-t * s.K i)) := by
  classical
  obtain ⟨g,d₀,r₀,f₀⟩ := h
  have hm : 0 ≤ m := le_trans (by simpa) hle
  let d := d₀ ⊔ singleRaw s v.toPlace t
  have rd : Rep m d := (sup_eq_left.mpr hle) ▸ (r₀.sup (rep_single s v.toPlace t))
  have fd : M.Fits d := f₀.mono (.of_forall fun _ _ ↦ le_max_left ..)
  have dt (i) : t ≤ d i v :=
    le_trans (by rw [singleRaw_here]; exact le_ceil _ (s.K_pos _) t)
      (le_max_right (d₀ i v.toPlace) (singleRaw s v.toPlace t i v.toPlace))
  have dn (i) (w : Place F) : 0 ≤ d i w := by
    by_cases he : w = v
    · exact he ▸ ht.trans (dt i)
    · rw [← singleRaw_there v.toPlace s t i w he]
      exact le_max_right ..
  obtain ⟨p,rp,pz⟩ := horizon_rep s F m.deg
  obtain ⟨q,rq,qf,a,na,fa⟩ := (rp.sub rd).nonzero (by rw [deg_sub, deg_horizon]; exact sub_nonneg.mpr le_rfl)
  have qn (i) (w : FinPlace F) : q i w = - d i w := by
    rw [qf]
    exact (show p i w - d i w = _ by rw [pz, zero_sub])
  have ba : (scalar a).Budget (horizon s F m.deg - m) := ⟨rfl, _, rq, fa⟩
  have fd' := fa.smul fd
  refine ⟨a, na, ba, fun b hb ↦ ?_⟩
  have b0 : 0 ≤ b := by
    refine le_trans ?_ hb.le
    simpa using deg_mono hm
  let OK (i) (x : F) : Prop :=
    (∀ w : FinPlace F, w.toPlace.abv x ≤ 1) ∧
    (∀ w : InfinitePlace F, w x ≤ Real.exp (b * s.K i)) ∧
    (∀ (w : FinPlace F) y r, w.toPlace.abv (x * M i y r) ≤ 1) ∧
    (∀ (w : InfinitePlace F) y r, w (x * M i y r) ≤ Real.exp (b * s.K i)) ∧
    v.toPlace.abv x ≤ Real.exp (-t * s.K i)
  have ok : ∀ᶠ i in s.U, OK i (a i) := by
    have u := atArch (ba.mono (sub_le_self _ hm)) hb
    have u' := atArch ((ba.smul (show M.Budget m from ⟨g, d, rd, fd⟩)).mono (sub_add_cancel _ _).le) hb
    filter_upwards [u,u',fa,fd'] with i u u' fa fd'
    refine ⟨?_, fun w ↦ u w () (), ?_, u', ?_⟩
    · intro w
      apply le_trans (fa w () ())
      rw [qn, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (dn ..)) (s.cast_K_pos i).le
    · intro w y r
      apply le_trans (fd' w y r)
      simp [qn]
    · apply le_trans (fa v () ())
      rw [qn, Real.exp_le_exp]
      gcongr
      exact dt i
  let z : s.ι → F := fun i ↦ if OK i (a i) then a i else 0
  have hz (i) : OK i (z i) := by
    unfold z
    split
    · assumption
    · simp [OK, (Real.exp_pos _).le]
  exact ⟨z, ok.mono (fun _ hi ↦ (ite_eq_left hi).symm),
    ⟨rfl, b0, fun i w _ _ ↦ (hz i).1 w, fun i w _ _ ↦ (hz i).2.1 w⟩,
    ⟨g, b0, fun i ↦ (hz i).2.2.1, fun i ↦ (hz i).2.2.2.1⟩,
    fun i ↦ (hz i).2.2.2.2⟩

lemma Admissible.clear [AdeleBoxBound] (h : M.Admissible) (v : FinPlace F) :
    ∃ z : s.ι → F, (scalar z).Integral ∧ (∀ᶠ i in s.U, z i ≠ 0) ∧ (z • M).Integral := by
  obtain ⟨m,h⟩ := h
  obtain ⟨a, na, -, ha⟩ := (h.mono (le_sup_left (b := 0))).clear v le_rfl
    (by rw [single_zero]; exact le_sup_right)
  obtain ⟨z,az,b,c,-⟩ := ha _ (lt_add_one _)
  exact ⟨z, b.integral, az.mono (fun i hi ↦ hi ▸ na i), c.integral⟩

end Mat
end OAI.NumberTheory.Langlands.OC
