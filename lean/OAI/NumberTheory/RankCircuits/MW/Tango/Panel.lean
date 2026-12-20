module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.RankCircuits.MW.Tango.Market

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset Axis

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}
  {X : Type*} [PseudoMetricSpace X]

inductive Panel (ι : Type)
  | straight
  | tilt (i j : ι) (h : i ≠ j)

open Panel

/-- Sum with two special terms pulled out. -/
lemma sum_two (f : ι → ℝ) {i j : ι} (h : i ≠ j) :
    (∑ k, f k) = (f i + f j) + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [← add_sum_erase _ f (mem_univ i),
    ← add_sum_erase _ f (mem_erase.mpr ⟨h.symm,mem_univ _⟩),add_assoc]

lemma replace_two (f g : ι → ℝ) {i j : ι} (h : i ≠ j)
    (he : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    (∑ k, f k) = (∑ k, g k) + (f i + f j - g i - g j) := by
  rw [sum_two f h, sum_two g h]
  have : (∑ k ∈ (univ.erase i).erase j, f k) = ∑ k ∈ (univ.erase i).erase j, g k := by
    focus_sum +ae
    intro k hk
    rw [mem_erase, mem_erase] at hk
    exact he k hk.2.1 hk.1
  cash

def Panel.pole : Panel ι → ι → Pole ι
  | straight => .single
  | tilt i j h => fun k => if k=i then .plus i j h else if k=j then .minus i j h else .single k

def Pole.size : Pole ι → ℝ
  | .single _ => 1
  | .plus _ _ _ | .minus _ _ _ => 2

lemma Pole.size_pos (p : Pole ι) : 0 < p.size := by cases p <;> rw [size] <;> cash

def Panel.row (p : Panel ι) (W : Mark ι) : Mark ι :=
  match p with
  | straight => W
  | tilt i j _ => fun k =>
    if k=i then (2:ℝ)⁻¹ • (W i + W j)
    else if k=j then (2:ℝ)⁻¹ • (W i - W j)
    else W k

lemma row_valid {R : Subring ℝ} {W : Mark ι} (hw : ∀ i j, W i j ∈ R)
    (p : Panel ι) : Valid R (p.row W) := by
  intro k
  cases p with
  | straight => exact Admits.of_in (hw k)
  | tilt i j _ =>
    simp only [Panel.row]
    split
    · intro l
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by cash), one_mul,
        Pi.add_apply]
      exact R.add_mem (hw _ _) (hw _ _)
    split
    · intro l
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by cash), one_mul,
        Pi.sub_apply]
      exact R.sub_mem (hw _ _) (hw _ _)
    exact Admits.of_in (hw k)

lemma panel_push (p : Panel ι) (W : Mark ι) :
    (∑ i, push (p.pole i) (p.row W i)) = W := by
  ext a' b'
  simp only [Finset.sum_apply]
  have st : (∑ i, push (.single i) (W i) a' b') = W a' b' := by
    simp [push, Pole.vec, Pi.single_apply]
  cases p with
  | straight => exact st
  | tilt i j h =>
    rw [replace_two _ (fun i => push (.single i) (W i) a' b') h, st]
    · simp only [Panel.pole, Panel.row, ite_eq_left, ite_eq_right h.symm,
        push, Pole.vec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      cash
    intro k hi hj
    simp [Panel.pole, Panel.row, hi, hj]

def load (p : Panel ι) (W : Mark ι) (i : ι) : ℝ :=
  mass (p.row W i) * (p.pole i).size

lemma load_nn (p : Panel ι) (W : Mark ι) (i : ι) : 0 ≤ load p W i :=
  mul_nonneg (mass_nonneg _) (Pole.size_pos _).le

lemma load_straight (W : Mark ι) (i : ι) :
    load straight W i = mass (W i) := mul_one _

lemma load_sum (p : Panel ι) (W : Mark ι) :
    (∑ i, load p W i) = ∑ i, mass (W i) := by
  cases p with
  | straight => simp [load_straight]
  | tilt i j h =>
    rw [replace_two _ (fun i => mass (W i)) h]
    · suffices load (.tilt i j h) W i + load (.tilt i j h) W j =
          mass (W i) + mass (W j) by cash
      simp only [load, Panel.row, Panel.pole, ite_eq_left, ite_eq_right h.symm,
        Pole.size, mass_smul]
      unfold mass
      focus_sum; intro k; rw [Pi.add_apply,Pi.sub_apply]
      cash
    intro k hi hj
    simp [load, Panel.pole, Panel.row, hi, hj, Pole.size]

lemma load_sub (W : Mark ι) {i j : ι} (h : i ≠ j) :
    load (.tilt i j h) W i - load (.tilt i j h) W j =
      2 * ∑ k, W i k * W j k := by
  simp only [load, Panel.row, Panel.pole, ite_eq_left, ite_eq_right h.symm, Pole.size, mass_smul]
  unfold mass
  focus_sum; intro k; rw [Pi.add_apply,Pi.sub_apply]
  cash

open Market
open Real (exp)

/-- Parameters in a panel chart. u varies toward a remote cusp,
v is the row log-coordinate, c marker log-coordinates. -/
structure Cell (ι : Type) where
  u : ℝ
  v : ℝ
  c : ι → ℝ

def sep (r s : Cell ι) : ℝ :=
  (r.u-s.u)^2 + (r.v-s.v)^2 + (∑ i, (r.c i - s.c i)^2) / 2

def rent (B : ℝ) (s : Cell ι) : ℝ :=
  B * ∑ i, exp (s.u + s.c i)

def rate (p : Panel ι) (s : Cell ι) (i : ι) : ℝ :=
  (p.pole i).size * exp (s.v + s.c i)

structure Patch (M : Market ι X) (p : Panel ι) (Y : Cell ι → X) (B : ℝ) : Prop where
  nn : 0 ≤ B
  iso : ∀ r s, dist (Y r) (Y s) ^ 2 = sep r s
  reg : ∀ s, M.Reg (Y s)
  free : ∀ s, M.Price 0 (Y s) (rent B s)
  post : ∀ s i, M.Post (Y s) (p.pole i) (rate p s i)

def tariff (p : Panel ι) (W : Mark ι) (s : Cell ι) : ℝ :=
  ∑ i, load p W i * exp (s.v + s.c i)

/-- Cusp shrinking all but one axis. -/
def cut (s : Cell ι) (n : ι) (t : ℝ) : Cell ι :=
  ⟨s.u-t, s.v, fun i => if i=n then s.c i else s.c i - t⟩

lemma rent_cut {B t : ℝ} (hB : 0 ≤ B) (s : Cell ι) (n : ι) (ht : 0 ≤ t) :
    rent B (cut s n t) ≤ rent B s * exp (-t) := by
  unfold rent
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  focus_sum
  intro i
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [cut]
  split <;> cash

lemma rate_cut (p : Panel ι) (s : Cell ι) (n : ι) (t : ℝ) :
    rate p (cut s n t) n = rate p s n := by simp [rate, cut]

/-- Uniform budget along a cusp. -/
lemma decay {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, C * exp (-t) ≤ ε := by
  refine ⟨max (C/ε) 0, by cash, fun t ht => ?_⟩
  have h1 := (div_le_iff₀ he).mp ((le_max_left (C/ε) 0).trans ht)
  have h2 : C ≤ exp t * ε := by cash only [he,h1,Real.add_one_le_exp t]
  have h3 : exp t * exp (-t) = 1 := by rw [← Real.exp_add]; simp
  cash only [h2,h3,Real.exp_pos (-t)]

private lemma sep_scale {r s x y : Cell ι} {t : ℝ}
    (hu : r.u - s.u = t * (x.u - y.u))
    (hv : r.v - s.v = t * (x.v - y.v))
    (hc : ∀ i, r.c i - s.c i = t * (x.c i - y.c i)) :
    sep r s = t^2 * sep x y := by
  simp only [sep, hu, hv, hc, mul_pow]
  rw [← Finset.mul_sum]
  cash

namespace Patch
variable {M : Market ι X} {p : Panel ι} {Y : Cell ι → X} {B : ℝ}
  (P : Patch M p Y B)
include P

lemma between {x y z : Cell ι} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : z.u = (1-t)*x.u + t*y.u)
    (hv : z.v = (1-t)*x.v + t*y.v)
    (hc : ∀ i, z.c i = (1-t)*x.c i + t*y.c i) :
    Between (Y x) (Y z) (Y y) t := by
  refine ⟨ht,ht',?_,?_⟩
  · rw [dist_comm (Y z),P.iso,P.iso]
    refine sep_scale (by cash) (by cash) (fun i => by cash [hc i])
  · rw [P.iso,P.iso]
    refine sep_scale (by cash) (by cash) (fun i => by cash [hc i])

private lemma cut_mid (s : Cell ι) (n : ι) (t : ℝ) :
    Between (Y s) (Y (cut s n t)) (Y (cut s n (2*t))) (1/2) := by
  refine P.between (by cash) (by cash) ?_ ?_ (fun i => ?_) <;> simp only [cut]
  · cash
  · cash
  split <;> cash

lemma live_zero (s : Cell ι) : M.Live 0 (Y s) := ⟨Valid.zero,_,P.free s⟩


private lemma price_sum (z : Mark ι) (hz : Valid M.R z)
    (K : Finset ι) (s : Cell ι) :
    M.Live (∑ i ∈ K, push (p.pole i) (z i)) (Y s) ∧
    M.spot (∑ i ∈ K, push (p.pole i) (z i)) (Y s) =
      M.spot 0 (Y s) + ∑ i ∈ K, mass (z i) * rate p s i := by
  induction K using Finset.induction_on generalizing s with
  | empty =>
    rw [sum_empty,sum_empty,add_zero]
    exact ⟨P.live_zero _,rfl⟩
  | @insert n K hn ih =>
    have post := P.post s n
    rw [sum_insert hn, sum_insert hn, add_comm (push _ _)]
    refine ⟨post.add (ih s).1 (hz n), ?_⟩
    rw [Market.extend (ih s).1 post (hz n) ?_, (ih s).2]
    · cash only
    intro ε he
    let W := ∑ i ∈ K, push (p.pole i) (z i)
    let bill r := ∑ i ∈ K, mass (z i) * rate p r i
    obtain ⟨T,hT,good⟩ := decay he (rent B s + bill s)
    have low (t : ℝ) (ht : T ≤ t) : M.Price W (Y (cut s n t)) ε := by
      let r := cut s n t
      refine up (ih r).1.val (ih r).1.price (le_trans ?_ (good t ht))
      rw [(ih r).2,add_mul]
      apply add_le_add
      · exact le_trans (spot_le Valid.zero (P.free r)) (rent_cut P.nn _ _ (hT.trans ht))
      apply le_of_eq
      unfold bill
      focus_sum +ae
      intro i hi
      have ne : i ≠ n := fun h => hn (h ▸ hi)
      have dec : r.v + r.c i = s.v + s.c i + -t := by
        simp only [r,cut,ite_eq_right ne]; cash
      rw [rate,dec,Real.exp_add,rate]
      cash only
    have post' t := P.post (cut s n t) n
    simp only [rate_cut] at post'
    exact ⟨_,_,P.cut_mid s n T,low T le_rfl,low _ (by cash),post' _,post' _⟩

theorem spot_price {W : Mark ι} (hw : Valid M.R (p.row W)) (s : Cell ι) :
    M.Live W (Y s) ∧
    M.spot W (Y s) = M.spot 0 (Y s) + tariff p W s := by
  simpa only [panel_push, tariff, load, rate, ← mul_assoc] using
    P.price_sum _ hw univ s

theorem bid {W : Mark ι} (hw : Valid M.R (p.row W)) (s : Cell ι) (h : ℝ)
    (hh : rent B s + tariff p W s ≤ h) : M.Price W (Y s) h := by
  obtain ⟨f,q⟩ := P.spot_price hw s
  exact up f.val f.price (by cash [spot_le Valid.zero (P.free s)])

end Patch
end OAI.NumberTheory.RankCircuits.MW.Tango
