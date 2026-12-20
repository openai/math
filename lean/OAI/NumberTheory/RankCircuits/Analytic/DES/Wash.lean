module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Shadow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally
open scoped Topology

def tone (u t : ℝ) := Complex.exp (u * t * Complex.I)

lemma norm_tone (u t : ℝ) : ‖tone u t‖ = 1 := by
  rw [tone,Complex.norm_exp,← Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.I_re,mul_zero,exp_zero]

lemma tone_zero (t : ℝ) : tone 0 t = 1 := by simp [tone]

lemma tone_add (u v t : ℝ) : tone (u+v) t = tone u t * tone v t := by
  simp [tone,add_mul,Complex.exp_add]

/-- Probability on positive times. -/
structure Stroke where
  times : Finset ℝ
  wt : ℝ → ℝ
  nn : ∀ i ∈ times, 0 ≤ wt i
  total : (∑ i ∈ times, wt i) = 1

def Stroke.probe (s : Stroke) (u : ℝ) :=
  ∑ i ∈ s.times, s.wt i * tone u i

def Stroke.Ready (s : Stroke) (L B : ℝ) :=
  Gaps L s.times ∧
  ∀ i ∈ s.times, 2 * exp (-i/10) ≤ s.wt i ∧ B * s.wt i ≤ 1


structure Wash (L B : ℝ) where
  stroke : ℕ → Stroke
  ready : ∀ᶠ n in atTop, (stroke n).Ready L B
  fee : Tendsto (fun n => energyFee (stroke n).times (stroke n).wt) atTop (𝓝 0)
  probe (u : ℝ) : Tendsto (fun n => (stroke n).probe u) atTop (𝓝 (if u = 0 then 1 else 0))

namespace Harm

def note (n : ℕ) := 1 / (n+1 : ℝ)

lemma interval (n : ℕ) : ∃ m ≥ n,
    (∑ k ∈ Finset.Ico n m, note k) ∈ Set.Icc (n+1 : ℝ) (n+2) := by
  have ex : ∃ m, (n+1 : ℝ) ≤ ∑ k ∈ Finset.Ico n m, note k := by
    obtain ⟨m,mn,big⟩ := ((eventually_ge_atTop n).and (tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_ge_atTop (n+1 + ∑ k ∈ Finset.range n, note k)))).exists
    refine ⟨m,?_⟩
    rw [Finset.sum_Ico_eq_sub _ mn, le_sub_iff_add_le]
    exact big
  have h := Nat.find_spec ex
  have gt : n < Nat.find ex := by
    by_contra! le
    rw [Finset.Ico_eq_empty_of_le le,Finset.sum_empty] at h
    cash
  refine ⟨_,gt.le,h,?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  have small := Nat.find_min ex (show k < Nat.find ex by omega)
  rw [hk,Finset.sum_Ico_succ_top (by omega)]
  have : note k ≤ 1 := by cash unfold [note]
  cash

def last (n) := (interval n).choose
def span (n) := Finset.Ico n (last n)
def mass (n) := ∑ k ∈ span n, note k

lemma last_ge (n) : n ≤ last n := (interval n).choose_spec.1
lemma mass_ge (n : ℕ) : (n+1 : ℝ) ≤ mass n := (interval n).choose_spec.2.1
lemma mass_le (n) : mass n ≤ n+2 := (interval n).choose_spec.2.2

def slot (a : ℝ) (k : ℕ) := a * (k+1)

variable {a : ℝ}

lemma slot_strict (ha : 0 < a) : StrictMono (slot a) :=
  fun _ _ _ => by cash unfold [slot]

def weight (a : ℝ) (n : ℕ) (i : ℝ) := a / mass n / i

lemma weight_slot (ha : 0 < a) (n k : ℕ) :
    weight a n (slot a k) = note k / mass n := by
  rw [weight,slot,note]
  field_simp

def beat (ha : 0 < a) (n : ℕ) : Stroke where
  times := (span n).image (slot a)
  wt := weight a n
  nn i hi := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    cash [mass_ge n] unfold [weight,slot]
  total := by
    rw [Finset.sum_image (slot_strict ha).injective.injOn]
    simp_rw [weight_slot ha]
    rw [← Finset.sum_div]
    exact div_self (by change mass n ≠ 0; cash [mass_ge n])

lemma gaps (ha : 0 < a) (n : ℕ) : Gaps a (beat ha n).times := by
  constructor
  · intro i h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    cash unfold [slot]
  · intro i hi j hj lt
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · cash unfold [slot]

    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hi
    cash [(slot_strict ha).lt_iff_lt.mp lt] unfold [slot]

lemma fee (ha : 0 < a) (n : ℕ) :
    energyFee (beat ha n).times (beat ha n).wt = a / mass n := by
  refine Eq.trans ?_ ((congrArg (· * (a / mass n)) (beat ha n).total).trans (one_mul _))
  rw [energyFee,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [sq,mul_assoc]
  congr 1
  exact div_mul_cancel₀ _ ((gaps ha n).pos _ hi).ne'

lemma ready (B : ℝ) :
    ∀ᶠ n in atTop, ∀ a (ha : 0 < a), 1 ≤ a → (beat ha n).Ready a B := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.atTop_div_const (by cash : (0:ℝ)<10))
  obtain ⟨R,h⟩ := eventually_atTop.mp (t.eventually (ge_mem_nhds (by cash : (0:ℝ)<1/400)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R B))]
    with n big a ha one
  refine ⟨gaps ha n,?_⟩
  intro i hi
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hi
  have nk := (Finset.mem_Ico.mp hk).1
  have ni : (n:ℝ) + 1 ≤ i := by cash unfold [slot]
  change _ ≤ weight a n i ∧ B * weight a n i ≤ 1

  rw [weight,div_div,← mul_div_assoc]
  have mn := mass_ge n
  have p : 0 < mass n * i := by cash
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · have sm : (i/10)^2 * exp (-(i/10)) ≤ 1/400 := h i (by cash)
    rw [neg_div]
    cash [mass_le n, exp_pos (-(i/10)), 2*i - mass n, 2*i^2 - mass n*i]
  · cash [i-a,mass n-B] unfold [slot]

private lemma oscillation (f : ℕ → ℂ) (h : ∀ k, ‖f k‖ = 1) (n m : ℕ) (le : n ≤ m) :
    ‖∑ k ∈ Finset.Ico n m, note k * (f k - f (k+1))‖ ≤ 2 * note n := by
  have part (j : ℕ) (nj : n ≤ j) :
      ‖(∑ k ∈ Finset.Ico n j, note k * (f k - f (k+1))) + note j * f j‖ ≤
        2 * note n - note j := by
    induction j, nj using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty, zero_add,norm_mul,h,Complex.norm_real]
      cash unfold [note]
    | succ j nj ih =>
      rw [Finset.sum_Ico_succ_top nj, mul_sub, ← add_sub_assoc,
        sub_add, ← sub_mul, ← Complex.ofReal_sub]
      apply (norm_sub_le ..).trans
      rw [norm_mul,h,Complex.norm_real]
      have d : note (j+1) ≤ note j := by cash unfold [note]
      cash
  set s := ∑ k ∈ Finset.Ico n m, note k * (f k - f (k+1))
  have up := norm_sub_le (s + note m * f m) (note m * f m)
  rw [add_sub_cancel_right,norm_mul,h,Complex.norm_real] at up
  cash [part m le,show 0 < note m by cash unfold [note]]

lemma probe_bound (ha : 0 < a) (n : ℕ) (u : ℝ) :
    ‖(beat ha n).probe u‖ * mass n * ‖tone u a - 1‖ ≤ 2 * note n := by
  have mp : 0 < mass n := by cash [mass_ge n]
  rw [norm_sub_rev,
    show ‖(beat ha n).probe u‖ * mass n = ‖(beat ha n).probe u * mass n‖ by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg mp.le],
    ← norm_mul]
  apply le_trans (b := ‖∑ k ∈ span n,
    note k * (tone u (slot a k) - tone u (slot a (k+1)))‖)
  · apply le_of_eq; congr 1
    rw [Stroke.probe,beat]
    dsimp
    rw [Finset.sum_image (slot_strict ha).injective.injOn, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have shift : tone u (slot a (k+1)) = tone u (slot a k) * tone u a := by
      rw [show slot a (k+1) = slot a k + a by cash unfold [slot]]
      simp only [tone,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
    rw [weight_slot ha, shift, mul_right_comm _ _ (mass n : ℂ), Complex.ofReal_div,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr mp.ne'),mul_assoc, mul_one_sub]
  exact oscillation (fun k => tone u (slot a k)) (fun _ => norm_tone ..) _ _ (last_ge n)

lemma note_limit : Tendsto note atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma note_pos (n : ℕ) : 0 < note n := by cash unfold [note]

lemma avoids_alias (L u : ℝ) :
    ∀ᶠ n in atTop, |u| / 2 * note n ≤ ‖tone u (L + note n) - 1‖ := by
  by_cases h : tone u L = 1
  · have t := note_limit.const_mul |u|
    rw [mul_zero] at t
    filter_upwards [t.eventually (ge_mem_nhds (by cash : (0:ℝ)<1/2))] with n sm
    let x : ℂ := u * note n * Complex.I
    have eq : ‖x‖ = |u| * note n := by simp [x,abs_of_pos (note_pos n)]
    have add : tone u (L + note n) = tone u L * Complex.exp x := by
      simp only [tone, Complex.ofReal_add,mul_add,add_mul,Complex.exp_add,x]
    rw [add,h,one_mul]
    have e := Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by cash)
    cash [norm_sub_norm_le x (Complex.exp x - 1),
      norm_sub_rev x (Complex.exp x - 1), norm_nonneg x]
  · have t : Tendsto (fun n => tone u (L + note n)) atTop (𝓝 (tone u L)) := by
      unfold tone
      apply Tendsto.cexp
      have a := note_limit.const_add L
      rw [add_zero] at a
      exact (a.ofReal.const_mul _).mul_const _
    exact ((note_limit.const_mul (|u| / 2)).eventually_lt (t.sub_const 1).norm
      (by rw [mul_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr h))).mono (fun _ => le_of_lt)

lemma mass_limit : Tendsto mass atTop atTop :=
  tendsto_atTop_mono (fun n => by cash [mass_ge n]) tendsto_natCast_atTop_atTop

end Harm

open Harm

theorem wash {L : ℝ} (h : 1 ≤ L) (B : ℝ) : Nonempty (Wash L B) := by
  have hp (n) : 0 < L + note n := by cash [note_pos n]
  refine ⟨fun n => beat (hp n) n, ?_, ?_, ?_⟩
  · filter_upwards [ready B] with n hn
    obtain ⟨g,r⟩ := hn _ (hp n) (by cash [note_pos n])
    exact ⟨g.mono (by cash [note_pos n]),r⟩
  · simp_rw [fee]
    exact (note_limit.const_add L).div_atTop mass_limit
  · intro u
    split
    · subst u
      apply tendsto_const_nhds.congr
      intro n
      rw [Stroke.probe]
      simp_rw [tone_zero,mul_one, ← Complex.ofReal_sum, Stroke.total, Complex.ofReal_one]
    rename_i hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 4 / |u|)).div_atTop mass_limit)

    filter_upwards [avoids_alias L u] with n hn
    have m := mass_ge n
    rw [le_div_iff₀ (by cash), le_div_iff₀ (by cash)]
    cash [probe_bound (hp n) n u,note_pos n,norm_nonneg ((beat (hp n) n).probe u)]

end OAI.NumberTheory.RankCircuits.DES
