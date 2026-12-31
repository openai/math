module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Deeper
import OAI.NumberTheory.Langlands.PNT.IdealTheorem
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Two-sign window

If both signs resist power-saving exceptions, there are arbitrarily large stages
with both signs at high mass. We measure mass directly on places.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open PNT _root_.Filter Real
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
  (H : OpenSubgroup (AbsGal F)) (g : AbsGal F) (P : FinPlace F → Prop)

@[expose] public section

def Fires : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ∃ s : Finset (FinPlace F),
    (∀ v ∈ s, (v.q = v.p.val ∧ Hit H g v.aFrob) ∧ T+1 ≤ log v.q ∧ log v.q ≤ T+2) ∧
    c ≤ ∑ v ∈ s, log (v.q : ℝ) / v.q

/-- Supply of a sign, window of length 2, with given lower bound on mass. -/
def Warm (T δ : ℝ) (b : Bool) : Prop :=
  ∃ s : Finset (FinPlace F),
    (∀ v ∈ s, (v.q = v.p.val ∧ Hit H g v.aFrob) ∧ (P v ↔ b) ∧ T ≤ log v.q ∧ log v.q ≤ T+2) ∧
    δ ≤ ∑ v ∈ s, log (v.q : ℝ) / v.q

end

variable {H g P} {a : ℝ}

private theorem overlap (hf : Fires H g) (ha : 0 < a) :
    ∀ᶠ T in atTop, ∃ b : Bool,
      Warm H g P T (exp (-(a*T))) b ∧ Warm H g P (T+1) (exp (-(a*(T+1)))) b := by
  obtain ⟨c,hc,mass⟩ := hf
  have small : Tendsto (fun T => exp (-(a*T))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [mass,
    small.eventually (gt_mem_nhds (half_pos hc))] with T hm hs
  obtain ⟨t,good,hm⟩ := hm
  let s (b : Bool) := t.filter (fun v => P v ↔ b)
  let m (b : Bool) := ∑ v ∈ s b, log (v.q : ℝ) / v.q
  have add : m true + m false = ∑ v ∈ t, log (v.q : ℝ) / v.q := by
    simp only [m,s,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : P v <;> simp [h]
  obtain ⟨b,hb⟩ : ∃ b, exp (-(a*T)) ≤ m b := by
    change exp (-(a*T)) < _ at hs
    rw [←add] at hm
    by_contra! h
    linarith [h true,h false]
  have facts (v) (hv : v ∈ s b) :
      (v.q = v.p.val ∧ Hit H g v.aFrob) ∧ (P v ↔ b) ∧ T+1 ≤ log v.q ∧ log v.q ≤ T+2 := by
    obtain ⟨m,hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨hq,h⟩ := good v m
    exact ⟨hq,hp,h⟩
  refine ⟨b,⟨_, fun v hv => ?_, hb⟩, ⟨s b, fun v hv => ?_, ?_⟩⟩
  · obtain ⟨x,y,z,k⟩ := facts v hv
    exact ⟨x,y,by linarith,k⟩
  · obtain ⟨x,y,z,k⟩ := facts v hv
    exact ⟨x,y,z,by linarith⟩
  · exact le_trans (exp_le_exp.mpr (by nlinarith)) hb

private theorem cumulative (f : ℝ → ℝ) (h : Monotone f) {r : ℝ} (hr : 0 < r)
    (step : ∀ᶠ n : ℕ in atTop, f (exp (n+1)) ≤ f (exp n) + exp 1 * exp (r*n)) :
    ∃ C : ℝ, ∀ᶠ x in atTop, f x ≤ C * x^r := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp step
  have e : 0 < exp r - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hr)
  obtain ⟨C,hC,hf⟩ := exists_ge_ge (exp 1 / (exp r - 1)) (f (exp N))
  have c : 0 ≤ C := le_trans (by positivity) hC
  rw [div_le_iff₀ e] at hC
  have key (n : ℕ) (hn : N ≤ n) : f (exp n) ≤ C * exp (r*n) := by
    induction n, hn using Nat.le_induction with
    | base => exact hf.trans (le_mul_of_one_le_right c (one_le_exp (by positivity)))
    | succ n hn ih =>
      rw [Nat.cast_succ, mul_add, mul_one, exp_add (r * n)]
      have := mul_le_mul_of_nonneg_right hC (exp_pos (r*n)).le
      linarith [hN n hn]
  refine ⟨C * exp r, ?_⟩
  filter_upwards [eventually_ge_atTop (exp N)] with x hx
  have xp := (exp_pos _).trans_le hx
  have logN : N ≤ log x := (le_log_iff_exp_le xp).mpr hx
  let n := ⌈log x⌉₊
  have lo : log x ≤ n := Nat.le_ceil _
  have hi : (n : ℝ) ≤ log x + 1 :=
    (Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans logN)).le
  refine (h ((log_le_iff_le_exp xp).mp lo)).trans
    ((key n (by exact_mod_cast logN.trans lo)).trans ?_)
  rw [rpow_def_of_pos xp, mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) c

private theorem cold {b : Bool} (ha : 0 < a) (ha' : a < 1)
    (hc : ∀ᶠ n : ℕ in atTop, ¬ Warm H g P n (exp (-(a*n))) b) :
    Dyed H g P := by
  let s (x : ℝ) := ((ideals F).through x).filter (fun v => (v.q = v.p.val ∧ Hit H g v.aFrob) ∧ (P v ↔ b))
  have mono : Monotone s := fun _ _ h => Finset.filter_subset_filter _ ((ideals F).through_mono h)
  have mem {x v} : v ∈ s x ↔ (v.q : ℝ) ≤ x ∧ (v.q = v.p.val ∧ Hit H g v.aFrob) ∧ (P v ↔ b) := by
    simp [s]
  have step : ∀ᶠ n : ℕ in atTop, ((s (exp (n+1))).card : ℝ) ≤
      (s (exp n)).card + exp 1 * exp ((1-a)*n) := by
    filter_upwards [hc, eventually_ge_atTop 1] with n hn n1
    let t := s (exp (n+1)) \ s (exp n)
    have add : ((s (exp (n+1))).card : ℝ) = t.card + (s (exp n)).card := by
      unfold t
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card
        (mono (exp_le_exp.mpr (show (n:ℝ) ≤ n+1 by linarith)))).symm
    have facts (v) (hv : v ∈ t) :
        (v.q = v.p.val ∧ Hit H g v.aFrob) ∧ (P v ↔ b) ∧ n ≤ log v.q ∧ log v.q ≤ n+2 := by
      obtain ⟨hi,lo⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨hi,hq,hp⟩ := mem.mp hi
      have pos : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
      exact ⟨hq,hp,(le_log_iff_exp_le pos).mpr (le_of_not_gt fun hh =>
        lo (mem.mpr ⟨hh.le,hq,hp⟩)), ((log_le_iff_le_exp pos).mpr hi).trans (by linarith)⟩
    rw [add,add_comm]
    gcongr
    rw [←exp_add,show 1 + (1-a) * n = -(a*n) + (n+1) by ring, exp_add]
    have bound : (∑ v ∈ t, log (v.q : ℝ) / v.q) ≤ exp (-(a*n)) :=
      le_of_not_gt fun hh => hn ⟨t,facts,hh.le⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (exp_pos _).le)
    rw [Finset.sum_mul]
    refine le_trans (show (t.card : ℝ) ≤ ∑ _ ∈ t, (1 : ℝ) by simp) (Finset.sum_le_sum ?_)
    intro v hv
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < (v.q : ℝ) by exact_mod_cast v.q_pos), one_mul]
    exact (mem.mp (Finset.mem_sdiff.mp hv).1).1.trans
      (le_mul_of_one_le_left (exp_pos _).le (le_trans (by exact_mod_cast n1) (facts v hv).2.2.1))
  obtain ⟨C,hC⟩ := cumulative (fun x => (s x).card)
    (fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card (mono h))) (sub_pos.mpr ha') step
  refine ⟨!b, eventually_powerSavingPlaces_iff.mpr ?_⟩
  refine mem_powerSaving_iff.mpr ⟨a,ha,Asymptotics.isBigO_iff.mpr ⟨C,?_⟩⟩
  filter_upwards [hC, eventually_ge_atTop 0] with x hx x0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine le_trans (Nat.cast_le.mpr ?_) hx
  let z := (s x).image FinPlace.p
  refine le_trans (Set.ncard_le_ncard (t:=(z:Set Nat.Primes)) ?_ z.finite_toSet) ?_
  · rintro q ⟨le,(bad : ¬ ∀ v, _)⟩
    push Not at bad
    obtain ⟨v,rfl,qv,hit,hv⟩ := bad
    exact Finset.mem_image.mpr ⟨v, mem.mpr ⟨qv ▸ le,⟨qv,hit⟩,by cases b <;> simpa using hv⟩, rfl⟩
  · rw [Set.ncard_coe_finset]
    exact Finset.card_image_le

public theorem pairs (hf : Fires H g) (h : ¬ Dyed H g P) (ha : 0 < a) (ha' : a < 1) :
    ∃ᶠ T in atTop, ∀ b, Warm H g P T (exp (-(a*T))) b := by
  by_contra! bad
  let W (x : ℝ) := Warm H g P x (exp (-(a*x)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (bad.and (overlap (P:=P) hf ha)))
  obtain ⟨b,hb⟩ := (hn n le_rfl).1
  refine h (cold (b:=b) ha ha' ((eventually_ge_atTop n).mono ?_))
  intro m hm
  change ¬ W m b
  induction m, hm using Nat.le_induction with
  | base => exact hb
  | succ m hm ih =>
    obtain ⟨c,hc⟩ := (hn (m+1) (by omega)).1
    obtain ⟨d,h₁,h₂⟩ := (hn m hm).2
    have h₂' : W (m+1 : ℕ) d := by rw [Nat.cast_add,Nat.cast_one]; exact h₂
    have db : d ≠ b := by rintro rfl; exact ih h₁
    have dc : d ≠ c := by rintro rfl; exact hc h₂'
    have : b = c := by cases d <;> cases b <;> cases c <;> trivial
    rw [this]
    exact hc

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
