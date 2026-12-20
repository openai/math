module

public import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real Set

lemma exp_pair (x : ℝ) : exp x * exp (-x) = 1 := by rw [← exp_add]; simp

attribute [local cash_rule rhs] Real.exp_pos

/-- Unlimited quadratic-Gaussian gauge. -/
def free (s : ℝ) : ℝ := (s * log s - s) / 2

def plane (s h : ℝ) : ℝ := s * h - (exp h)^2 / 2

/-- Limit slopes to restrict gauge growth. -/
def gauge (g s : ℝ) : ℝ :=
  sSup (plane s '' Icc (-g) g)

lemma gauge_support {g : ℝ} (hg : 0 ≤ g) (s : ℝ) :
    ∃ h, |h| ≤ g ∧ gauge g s = plane s h ∧
      ∀ k, |k| ≤ g → plane s k ≤ gauge g s := by
  obtain ⟨h,hh,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -g ≤ g by cash))
    (f := plane s) (by unfold plane; fun_prop)
  have hi : IsGreatest (plane s '' Icc (-g) g) (plane s h) :=
    ⟨⟨h,hh,rfl⟩, by rintro _ ⟨k,hk,rfl⟩; exact hm hk⟩
  unfold gauge
  rw [hi.csSup_eq]
  exact ⟨h,abs_le.mpr hh,rfl,fun _ hk ↦ hm (abs_le.mp hk)⟩

lemma le_gauge (s : ℝ) {g h : ℝ} (hh : |h| ≤ g) :
    plane s h ≤ gauge g s :=
  (gauge_support (g := g) (by cash) s).choose_spec.2.2 _ hh

lemma gauge_lip {g : ℝ} (hg : 0 ≤ g) (x y : ℝ) :
    |gauge g x - gauge g y| ≤ g * |x-y| := by
  obtain ⟨hx,hx1,hx2,-⟩ := gauge_support hg x
  obtain ⟨hy,hy1,hy2,-⟩ := gauge_support hg y
  cash [le_gauge y hx1, le_gauge x hy1] unfold [plane]

lemma gauge_lipschitz {g : ℝ} (hg : 0 ≤ g) : LipschitzWith ⟨g,hg⟩ (gauge g) :=
  LipschitzWith.of_dist_le_mul (gauge_lip hg)

lemma gauge_le_free {g x : ℝ} (hg : 0 ≤ g) (hx : 0 < x) :
    gauge g x ≤ free x := by
  obtain ⟨h,-,e,-⟩ := gauge_support hg x
  have han := add_one_le_exp (2*h - log x)
  rw [exp_sub, exp_log hx, two_mul, exp_add] at han
  cash unfold [plane, free]

lemma free_le_gauge {g x : ℝ} (hg : 0 ≤ g) (hx : 0 < x) :
    free x ≤ gauge g x + exp (-g) * (1 + x^2) / 2 := by
  let v := (x + exp (-g)) / (1 + x * exp (-g))
  have hv : 0 < v := by cash
  have el : exp (-g) ≤ v := by cash [exp_le_one_iff.mpr (neg_nonpos.mpr hg)]
  have eh : v ≤ exp g := by cash [exp_pair g, add_one_le_exp g]
  have e : |log v / 2| ≤ g := by
    cash -zeta [(le_log_iff_exp_le hv).mpr el, (log_le_iff_le_exp hv).mpr eh]
  have ha := le_gauge x e
  rw [plane, pow_two, ← exp_add, add_halves, exp_log hv] at ha
  have iv : v ≤ x + exp (-g) := by cash
  have hv' : log x - x * exp (-g) ≤ log v := by
    rw [log_div (by cash) (by cash)]
    cash only [hx, log_le_log hx (show x ≤ x + exp (-g) by cash),
      log_le_sub_one_of_pos (show 0 < 1 + x * exp (-g) by cash)]
  cash -zeta unfold [free]

variable {t g : ℝ}

/-- Gauge on an integer occupation number n with scaling parameter t. -/
def G (t g : ℝ) (n : ℕ) := t * gauge g (n / t)

lemma G_lip (ht : 0 < t) (hg : 0 ≤ g) {m n : ℕ} (h : m ≤ n) :
    |G t g m - G t g n| ≤ g * (n - (m : ℝ)) := by
  cash [gauge_lip hg (m/t) (n/t), g*|m/t-n/t|] unfold [G]

lemma G_support (ht : 0 < t) (hg : 0 ≤ g) (m : ℕ) :
    ∃ h, |h| ≤ g ∧ G t g m = m*h - t*((exp h)^2/2) := by
  obtain ⟨h,hh,e,-⟩ := gauge_support hg (m/t)
  exact ⟨h,hh,by cash [m*h] unfold [G, plane]⟩

lemma pow_bound (ht : 0 < t) (hg : 0 ≤ g) (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (he : r ≤ exp g) :
    r^m ≤ exp (G t g m + t*(r^2 + exp (-g))/2) := by
  let s := max r (exp (-g))
  have hs : 0 < s := by cash
  have hl : |log s| ≤ g := by
    exact abs_le.mpr ⟨(le_log_iff_exp_le hs).mpr (by cash),
      (log_le_iff_le_exp hs).mpr (by cash [exp_le_exp.mpr (show -g ≤ g by cash)])⟩
  refine (pow_le_pow_left₀ hr (show r ≤ s by cash) _).trans ?_
  nth_rw 1 [← exp_log hs, ← exp_nat_mul]
  apply exp_le_exp.mpr
  have sh : s^2 ≤ r^2 + exp (-g) := by cash [exp_le_one_iff.mpr (neg_nonpos.mpr hg)]
  cash -zeta [le_gauge (m/t) hl, exp_log hs, m*log s] unfold [G, plane]

end OAI.NumberTheory.RankCircuits.GScan
