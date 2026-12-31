module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.PressureBill
public import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Leakage via uncrossing

Suppose the mark F has a good approximant coming from a level of the
response Q, and suppose we have a restricted area bound `Pays` on F ∨ Y,
with F, Y disjoint. Then the leakage of P, optimizer for charge kF, into
Y is at most this restricted-area error plus small terms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open MeasureTheory

lemma pair_eq_draw {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {Q : Score L} {s : ℝ} (hs : 0 ≤ s) (hq : Q.InRange 0 s) (Y : L) :
    Q.pair (.ind Y) = draw Q Y s := by
  have hb : Q.Bounded := ⟨_, _, hq⟩
  rw [(Score.pair_ind_by_layer hb.l2.l1 Y).2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 s),
    draw, intervalIntegral.integral_of_le hs]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [ite_eq_right ht.1.not_ge, sub_zero, inf_comm]
  · intro t ht
    by_cases he : t ≤ 0
    · have hh := hq.1 t
      rw [Score.ge_constant, ite_eq_left he, top_le_iff] at hh
      simp [he, hh]
    · have ht' : ¬t ≤ s := fun e => ht ⟨lt_of_not_ge he, e⟩
      have hh := hq.2 t
      rw [Score.ge_constant, ite_eq_right ht', le_bot_iff] at hh
      simp [he, hh]

variable {V : Type} {n : V → ℝ} {R : AR n} {X : R.C}
  {b : Sb (R.gen X) → ℝ} {F Y : Sb (R.gen X)} {P Q : Score (Sb (R.gen X))}
  {k : ℝ}

lemma Best.uncross {a} (hp : Best R a P) (hq : Best R b Q) (s t : ℝ) :
    let U := P.ge s
    let Z := Q.ge t
    (s - t) * gap U Z ≤ a U - a (U ⊓ Z) + (b Z - b (U ⊔ Z)) := by
  intro U Z
  have h : R.d X U + R.d X Z +
      (↑(a (U ⊓ Z) - s * rk (U ⊓ Z)) + ↑(b (U ⊔ Z) - t * rk (U ⊔ Z))) ≤
      (R.d X U + ↑(a U - s * rk U)) + (R.d X Z + ↑(b Z - t * rk Z)) := by
    apply (add_le_add (R.d_super X U Z) le_rfl).trans
    rw [add_comm (R.d X (U ⊔ Z)), add_add_add_comm]
    exact add_le_add (hp s _) (hq t _)
  have hU : (↑(R.d X U).toReal : EReal) = R.d X U := hp.finite _
  have hZ : (↑(R.d X Z).toReal : EReal) = R.d X Z := hq.finite _
  rw [← hU, ← hZ] at h
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [gap]
  linear_combination h + t * rk_sup_add_rk_inf U Z

lemma optim_inRange (hp : Optim R k F P) (hf : R.Flat) (hk : 0 ≤ k)
    {k' : ℝ} (hk' : k ≤ k') : P.InRange 0 k' := by
  have cmp (t U) (hu : R.d X U = 0) :
      k * rk (U ⊓ F) - t * rk U ≤ k * rk (P.ge t ⊓ F) - t * rk (P.ge t) := by
    have h := (hp t U).trans (add_le_add (hf.d_nonpos X _) le_rfl)
    simpa only [gain, hu, zero_add, EReal.coe_le_coe_iff] using h
  constructor
  · intro t
    rw [Score.ge_constant]
    split
    · rename_i ht
      rw [P.ge_eq]
      refine le_iInf₂ fun s hs => ?_
      rw [top_le_iff]
      refine eq_of_le_of_rk_ge le_top
        ((mul_le_mul_iff_right₀ (show 0 < -s by linarith)).mp ?_)
      have h := cmp s ⊤ (hf.d_top X)
      rw [top_inf_eq] at h
      have hh : rk (P.ge s ⊓ F) ≤ rk F := rk_mono inf_le_right
      linarith only [h, mul_le_mul_of_nonneg_left hh hk]
    · exact bot_le
  · intro t
    rw [Score.ge_constant]
    split
    · exact le_top
    rename_i ht
    rw [le_bot_iff]
    refine (eq_of_le_of_rk_ge bot_le
      ((mul_le_mul_iff_right₀ (show 0 < t - k by linarith)).mp ?_)).symm
    have h := cmp t ⊥ (R.d_bot X)
    rw [bot_inf_eq, rk_bot] at h
    rw [rk_bot]
    have hh : rk (P.ge t ⊓ F) ≤ rk (P.ge t) := rk_mono inf_le_left
    linarith only [h, mul_le_mul_of_nonneg_left hh hk]

/-- The responding score approximately engulfs levels of the optimizer for kF,
to the extent that the responding level captures F. -/
lemma optim_gap (hp : Optim R k F P) (hk : 0 ≤ k)
    (hq : Best R b Q) (hb : Monotone b) (s t) :
    (s - t) * gap (P.ge s) (Q.ge t) ≤ k * gap F (Q.ge t) := by
  have hp' : Best R (fun U => k * rk (U ⊓ F)) P := hp
  apply (hp'.uncross hq s t).trans
  apply (add_le_of_nonpos_right (sub_nonpos.mpr (hb le_sup_right))).trans
  rw [← mul_sub, show P.ge s ⊓ Q.ge t ⊓ F = P.ge s ⊓ F ⊓ Q.ge t by ac_rfl]
  exact mul_le_mul_of_nonneg_left (gap_mono_left inf_le_right _) hk

private lemma pointwise (hd : F ⊓ Y = ⊥) (U Z : Sb (R.gen X)) :
    rk (U ⊓ Y) ≤
      rk (Z ⊓ (F ⊔ Y)) + (gap U Z + gap F Z - rk F) := by
  have hr : rk ((F ⊓ Z) ⊔ (U ⊓ Y ⊓ Z)) ≤ rk (Z ⊓ (F ⊔ Y)) :=
    rk_mono (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_right ((inf_le_left.trans inf_le_right).trans le_sup_right)))
  have e : (F ⊓ Z) ⊓ (U ⊓ Y ⊓ Z) = ⊥ := by
    apply bot_unique
    rw [← hd]
    exact inf_le_inf inf_le_left (inf_le_left.trans inf_le_right)

  have h := rk_sup_add_rk_inf (F ⊓ Z) (U ⊓ Y ⊓ Z)
  rw [e, rk_bot] at h
  have g : gap (U ⊓ Y) Z ≤ gap U Z := gap_mono_left inf_le_left Z
  rw [gap] at g
  rw [show gap F Z = _ - _ from rfl]
  linarith only [hr, h, g]

lemma optim_pair_le (hp : Optim R k F P) (hf : R.Flat) (hk : 0 ≤ k)
    (hq : Best R b Q) (hb : Monotone b) (hd : F ⊓ Y = ⊥)
    {e u : ℝ} (he : gap F (Q.ge k) ≤ e) (hu : 0 < u) :
    P.pair (.ind Y) ≤ draw Q (F ⊔ Y) k + k * (k * e / u + e - rk F) + u * rk Y := by
  let f t := rk (P.ge t ⊓ Y)
  let g t := rk (Q.ge t ⊓ (F ⊔ Y))
  have haf : Antitone f := fun _ _ h => rk_mono (inf_le_inf (P.ge_antitone h) le_rfl)
  have haf' : Antitone (fun t => f (t + u)) := fun _ _ h => haf (by gcongr)
  have hag : Antitone g := fun _ _ h => rk_mono (inf_le_inf (Q.ge_antitone h) le_rfl)
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hu.le
    haf.intervalIntegrable (g := fun _ => rk Y) intervalIntegrable_const
    (fun _ _ => rk_mono inf_le_right)
  have hh (t) (ht : t ∈ Set.Icc 0 k) :
      f (t + u) ≤ g t + (k * e / u + e - rk F) := by
    apply (pointwise hd _ (Q.ge t)).trans

    have hgap := (gap_anti_right (Q.ge_antitone ht.2) F).trans he
    refine add_le_add le_rfl (sub_le_sub (add_le_add ?_ hgap) le_rfl)
    rw [le_div_iff₀' hu]
    have h := optim_gap hp hk hq hb (t + u) t
    rw [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hgap hk)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hk haf'.intervalIntegrable
    (hag.intervalIntegrable.add intervalIntegrable_const) hh
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  rw [intervalIntegral.integral_add hag.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_comp_add_right, zero_add] at h2
  rw [pair_eq_draw (add_nonneg hk hu.le) (optim_inRange hp hf hk (by linarith)), draw,
    ← intervalIntegral.integral_add_adjacent_intervals (b := u)
      haf.intervalIntegrable haf.intervalIntegrable, add_comm]
  exact add_le_add h2 h1

lemma Responds.leak {v : Bool → V} {z : (i : Bool) → Win.Track (R.win (v i) X)}
    {m T c : ℝ} (hq : Responds z m T c Q) (hc : 0 ≤ c)
    (hp : Optim R k F P) (hf : R.Flat) (hk : 0 ≤ k) (hd : F ⊓ Y = ⊥) (hm : rk F = m)
    {s e u E : ℝ} (hs : k ≤ s) (hs' : s ≤ T)
    (he : gap F (Q.ge s) ≤ e) (hu : 0 < u) (hpay : Pays m T Q (F ⊔ Y) E) :
    P.pair (.ind Y) ≤ E + k * (k * e / u + e) + u * rk Y := by
  obtain ⟨y, _, best⟩ := hq
  have hb : Monotone (localBill R y c) :=
    fun _ _ h => Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
      (rk_mono (inf_le_inf le_rfl (R.sp_mono _ h _ _))) (by positivity)
  have he' := (gap_anti_right (Q.ge_antitone hs) F).trans he
  apply (optim_pair_le hp hf hk best hb hd he' hu).trans
  have hT := (hk.trans hs).trans hs'
  have hm0 : 0 ≤ m := hm ▸ rk_nonneg F
  have ha : area m T k ≤ m * k :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hm0
  rw [hm]
  linarith only [ha, hpay hk (hs.trans hs')]

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
