module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Tax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Real Filter

namespace Eddy

/-- Binary entropy potential, stopped at its minimum. -/
def stop (b : Band) := (b.a - b.b)/(b.a+b.b)

def L (b : Band) (t : ℝ) := (1+t)/(1 + stop b)
def R (b : Band) (t : ℝ) := (1-t)/(1 - stop b)

def energy (b : Band) (t : ℝ) := (1+t)*log (L b t) + (1-t)*log (R b t)

def pot (b : Band) (t : ℝ) := energy b (max (stop b) t)

variable (b : Band)

lemma stop_mem : stop b ∈ Set.Ioo (-1) 0 := by
  have h := add_pos b.pos b.pos'
  exact ⟨(lt_div_iff₀ h).mpr (by linarith [b.pos]),
    div_neg_of_neg_of_pos (sub_neg.mpr b.lt) h⟩

lemma posL : 0 < 1 + stop b := neg_lt_iff_pos_add'.mp (stop_mem b).1

lemma posR : 0 < 1 - stop b := sub_pos.mpr ((stop_mem b).2.trans zero_lt_one)

lemma pot_bot : pot b (-1) = 0 := by
  rw [pot,max_eq_left (stop_mem b).1.le]
  simp [energy,L,R,(posL b).ne',(posR b).ne']

lemma L_eq (t : ℝ) : L b t = (1+t)*(b.a+b.b)/(2*b.a) := by
  have h : 1 + stop b = 2*b.a/(b.a+b.b) := by
    unfold stop
    field_simp [(add_pos b.pos b.pos').ne']
    ring
  rw [L,h,div_div_eq_mul_div]

lemma R_eq (t : ℝ) : R b t = (1-t)*(b.a+b.b)/(2*b.b) := by
  have h : 1 - stop b = 2*b.b/(b.a+b.b) := by
    unfold stop
    field_simp [(add_pos b.pos b.pos').ne']
    ring
  rw [R,h,div_div_eq_mul_div]

lemma pot_top : pot b 0 = b.rate := by
  rw [pot,max_eq_right (stop_mem b).2.le,energy,L_eq,R_eq]
  simp only [add_zero,sub_zero,one_mul]
  have := b.pos
  have := b.pos'
  rw [← log_mul (by positivity) (by positivity),div_mul_div_comm,Band.rate]
  ring_nf

lemma slope {t : ℝ} (tp : 0 < 1+t) (tm : 0 < 1-t) :
    log (L b t) - log (R b t) ≤ span b t := by
  have pl : 0 < L b t := div_pos tp (posL b)
  have pr : 0 < R b t := div_pos tm (posR b)
  have e : L b t / R b t = b.b/(1-t)/(b.a/(1+t)) := by
    rw [L_eq,R_eq]
    have := b.pos
    have := b.pos'
    field_simp
  rw [← log_div pl.ne' pr.ne', e]
  exact le_max_right _ _

lemma bregman {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    x * (log (y/c) - log (x/c)) ≤ y - x := by
  rw [← log_div (by positivity) (by positivity), div_div_div_cancel_right₀ hc.ne']
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
    (by rw [mul_sub, mul_div_cancel₀ _ hx.ne',mul_one])

lemma energy_le {s t : ℝ} (hs : -1 < s) (st : s ≤ t) (ht : t < 1) :
    energy b t ≤ energy b s + (t-s)*span b t := by
  have sl := neg_lt_iff_pos_add'.mp hs
  have tl := neg_lt_iff_pos_add'.mp (hs.trans_le st)
  have tr := sub_pos.mpr ht
  have sr := sub_pos.mpr (st.trans_lt ht)
  have e := mul_le_mul_of_nonneg_left (slope b tl tr) (sub_nonneg.mpr st)
  unfold energy
  unfold L R at *
  linarith [bregman sl tl (posL b),bregman sr tr (posR b)]

lemma pot_le {s t : ℝ} (st : s ≤ t) (ht : t < 1) :
    pot b t ≤ pot b s + (t-s)*span b t := by
  have p : 0 ≤ span b t := le_max_left _ _
  unfold pot
  rcases le_total t (stop b) with h|h
  · rw [max_eq_left h,max_eq_left (st.trans h)]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr st) p)
  · rw [max_eq_right h]
    exact (energy_le b ((stop_mem b).1.trans_le (le_max_left _ _))
      (max_le h st) ht).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right
          (by gcongr; exact le_max_right _ _) p) _)

theorem integrate {I : Type} [Fintype I] (b : I → Band) (p : ℝ → ℝ)
    (nonneg : ∀ t, 0 ≤ p t)
    (support : ∀ s t, -1 < s → s ≤ t → t ≤ 0 →
      p s + (t-s)*(∑ i, span (b i) s) ≤ p t) :
    ∑ i, (b i).rate ≤ p 0 := by
  have tend : Tendsto (fun n : ℕ => p 0 + (n:ℝ)⁻¹ * (∑ i, span (b i) 0)) atTop
      (nhds (p 0)) := by
    simpa using (((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const
      (∑ i, span (b i) 0)).const_add (p 0))
  apply ge_of_tendsto tend
  filter_upwards [eventually_gt_atTop 0] with n hn
  let h := (n:ℝ)⁻¹
  have hp : 0 < h := by unfold h; positivity
  let t (i : ℕ) := -1 + i * h
  have mono : StrictMono t := fun i j hij => add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hp) _
  have bot : t 0 = -1 := by simp [t]
  have top : t n = 0 := by
    have : (n:ℝ) ≠ 0 := by positivity
    simp [t,h,this]
  have step : ∀ m, 0 < m → m ≤ n →
      ∑ i, pot (b i) (t m) ≤ p (t m) + h * ∑ i, span (b i) (t m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro _ le
      have st := (mono (Nat.lt_succ_self m)).le
      have tm := (mono.monotone le).trans top.le
      have gap : t (m+1)-t m = h := by simp only [t,Nat.cast_add,Nat.cast_one]; ring
      refine (Finset.sum_le_sum (fun i _ => pot_le (b i) st (tm.trans_lt zero_lt_one))).trans ?_
      rw [Finset.sum_add_distrib,gap,← Finset.mul_sum]
      apply add_le_add_left
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · simpa [bot,pot_bot] using nonneg (t (0+1))
      · exact (ih hm (by omega)).trans
          (by rw [← gap]; exact support _ _ (bot.ge.trans_lt (mono hm)) st tm)
  simpa only [top,pot_top] using step n hn le_rfl

end Eddy

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
