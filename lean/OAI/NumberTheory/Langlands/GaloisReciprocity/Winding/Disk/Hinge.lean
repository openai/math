module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Gain

/-!
# Pricing tolerances for long ramps

A hinge pays exactly a quadratic in the slope. On a sufficiently long
remaining stretch, to target a given total shift, linearization around a
fixed slope gives an upper bound with small error.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

variable {X : Type} [Lattice X] [Ranked X] [BT X]
variable {V β a M E : ℝ}

def fare (a M E : ℝ) := a^2/2 * M + E

/-- Credit for starting at time s and height F, targeting slope a. -/
def credit (a s F : ℝ) := a*F - a^2/2 * s

@[simp] lemma credit_zero (a : ℝ) : credit a 0 0 = 0 := by simp [credit]

/-- Long enough future to finish at target slope within a given pricing error. -/
def Long (a M E : ℝ) : Prop :=
  ∀ ⦃s F⦄, 0 ≤ F → F ≤ s → s ≤ 3 →
    s ≤ M ∧ ∃ b ∈ Set.Icc (0:ℝ) 1, a*M = F + b*(M-s) ∧
      b^2/2 * (M-s) ≤ fare a M E - credit a s F

lemma exists_long (ha : 0 < a) (ha' : a < 1) (he : 0 < E) :
    ∃ M, 0 < M ∧ Long a M E := by
  obtain ⟨M,h⟩ := exists_gt (max (9/E + 3) (max (3/a) (3/(1-a))))
  obtain ⟨hM,h⟩ := max_lt_iff.mp h
  obtain ⟨hl,hu⟩ := max_lt_iff.mp h
  rw [div_lt_iff₀ ha] at hl
  rw [div_lt_iff₀ (sub_pos.mpr ha')] at hu
  have hm : 3 < M := (lt_add_of_pos_left _ (by positivity : 0 < 9/E)).trans hM
  refine ⟨M,(by norm_num : (0:ℝ) < 3).trans hm, ?_⟩
  intro s F hF hFs hs
  have hp : 0 < M-s := sub_pos.mpr (hs.trans_lt hm)
  let b := (a*M-F)/(M-s)
  have hb : b*(M-s) = a*M-F := div_mul_cancel₀ _ hp.ne'
  refine ⟨hs.trans hm.le, b, ⟨div_nonneg ?_ hp.le, (div_le_one hp).mpr ?_⟩,
    by rw [hb]; ring, ?_⟩
  · linarith only [hl,hs,hFs]
  · linarith only [hu,hF,hs]
  have hsq : (F-a*s)^2 ≤ (3:ℝ)^2 := by
    apply sq_le_sq'
    · linarith only [mul_le_of_le_one_left (hF.trans hFs) ha'.le, hF, hs]
    · exact (sub_le_self _ (mul_nonneg ha.le (hF.trans hFs))).trans (hFs.trans hs)
  have he' : 9 ≤ (M-s)*E :=
    (div_le_iff₀ he).mp (by linarith only [hM,hs])
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [fare,credit]
  linarith only [congrArg (· ^ 2) hb, hsq, he']

variable {r : ℝ → X} {s t : ℝ}

lemma Hinge.anti (h : Hinge V β r) (hs : 0 ≤ s) (hst : s ≤ t) : r t ≤ r s := by
  simpa [gap_eq_zero] using h hs hst ⟨le_rfl, zero_le_one⟩

lemma Hinge.step (h : Hinge V β r) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (F : ℝ) :
    gap (shift (r t) (V * (F+a*(t-s)))) (shift (r s) (V*F)) =
      β * (a^2/2 * (t-s)) := by
  rw [mul_add,add_comm (V*F),←shift_shift,gap_shift_shift]
  exact h hs hst ha

/-- Shifted endpoint. -/
def target (V a M : ℝ) (r : ℝ → X) := shift (r M) (V * (a*M))

lemma Hinge.finish (h : Hinge V β r) (hb : 0 ≤ β) (hl : Long a M E)
    {F} (hF : 0 ≤ F) (hFs : F ≤ s) (hs : s ≤ 3) :
    gap (target V a M r) (shift (r s) (V*F)) ≤ β * (fare a M E - credit a s F) := by
  obtain ⟨hle,b,hb',hM,hcost⟩ := hl hF hFs hs
  rw [target,hM,h.step (hF.trans hFs) hle hb']
  exact mul_le_mul_of_nonneg_left hcost hb

/-- Outer collar gain allowance. Numerical units normalized by cash. -/
def allowance (a M E : ℝ) (u : ℕ → ℝ) (k : ℕ) (s F : ℝ) :=
  k * fare a M E - tax u a k - credit (k*a) s F

lemma allowance_succ (a M E : ℝ) (u : ℕ → ℝ) (k : ℕ) (s F : ℝ) :
    let t := u k
    let b := ((k:ℝ)+1)*a
    let G := F + b*(t-s)
    allowance a M E u (k+1) s F =
      allowance a M E u k t G + (fare a M E - credit a t G) + b^2/2 * (t-s) := by
  dsimp only [allowance,credit]
  rw [Nat.cast_succ,tax_succ]
  ring

/-- Excess over n long fares, plus the contact tax. -/
def excess (V β a M E : ℝ) (x : X) (u : ℕ → ℝ) (r : ℕ → ℝ → X) (n : ℕ) :=
  gain x (fun i => target V a M (r i)) n / β - n * fare a M E + tax u a n

variable {n : ℕ} {u : ℕ → ℝ} {y : ℕ → ℝ → X}

/-- Outer estimate. Endpoint ramps branch off the base at decreasing
times. Pay successively with slope (number of remaining ramps) times a. -/
lemma excess_nonpos (hb : 0 < β) (hl : Long a M E) (ha : 0 ≤ a) (hna : n*a = 1)
    (hu : Antitone u) (h3 : ∀ i < n, u i ∈ Set.Icc 0 3)
    (hr : Hinge V β r) (hy : ∀ i < n, Hinge V β (y i))
    (hc : ∀ i < n, y i (u i) = r (u i)) :
    excess V β a M E (r 0) u y n ≤ 0 := by
  let T := fun i => target V a M (y i)
  suffices hall : ∀ k ≤ n, ∀ s F, 0 ≤ F → F ≤ s → (∀ i < k, s ≤ u i) →
      gain (shift (r s) (V*F)) T k ≤ β * allowance a M E u k s F by
    have h := hall n le_rfl 0 0 le_rfl le_rfl fun i hi => (h3 i hi).1
    rw [mul_zero,shift_zero,allowance,credit_zero,sub_zero] at h
    unfold excess
    rw [←add_sub_right_comm,←sub_sub_eq_add_sub,sub_nonpos,div_le_iff₀' hb]
    exact h
  intro k hk
  induction k with
  | zero => simp [allowance,credit]
  | succ k ih =>
    intro s F hF hFs hs
    let b := ((k:ℝ)+1)*a
    have hb0 : 0 ≤ b := by unfold b; positivity
    have hb1 : b ≤ 1 := by
      rw [←hna]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha
    let G := F + b * (u k - s)
    let z := shift (r (u k)) (V*G)
    have hst := hs k (by omega)
    have hd := sub_nonneg.mpr hst
    have hg0 : 0 ≤ G := add_nonneg hF (mul_nonneg hb0 hd)
    have hg : G ≤ u k :=
      (add_le_add hFs (mul_le_of_le_one_left hd hb1)).trans_eq (by ring)
    have hih := ih (by omega) (u k) G hg0 hg (fun i hi => hu hi.le)
    have hf := (hy k hk).finish hb.le hl hg0 hg (h3 k hk).2
    rw [hc k hk] at hf
    rw [allowance_succ,mul_add,mul_add]
    exact (gain_via _ _ _ z).trans (add_le_add
      ((gain_step ..).trans (add_le_add hih hf))
      (hr.step (hF.trans hFs) hst ⟨hb0,hb1⟩ F).le)

private lemma catch_stack {o goal : X} {P : Set X} {p : ℕ → X} {c : ℝ}
    (hp : ∀ i < n, p i ∈ P)
    (h : gap (shift goal V) (stack o (fun i => shift (p i) V) n) ≤ c) :
    Catch (shift o (-V)) P goal c := by
  intro S ho hP hS
  let w := stack o (fun i => shift (p i) V)
  refine ⟨shift (w n) (-V), ?_, ?_⟩
  · clear h
    induction n with
    | zero => exact ho
    | succ n ih =>
      change shift (w n ⊔ shift (p n) V) (-V) ∈ S
      rw [shift_sup,shift_shift,add_neg_cancel,shift_zero]
      exact hS _ (ih (fun i hi => hp i (by omega))) _ (hP (hp n (by omega)))
  · rwa [←gap_shift_shift _ _ V,shift_shift,neg_add_cancel,shift_zero]

omit [BT X] in
private lemma gap_chain {z o w : X} (hl : o ≤ w) (hu : w ≤ z ⊔ o) :
    gap z w + gap w o ≤ gap z o := by
  rw [gap_eq,gap_eq,gap_eq,sup_eq_left.mpr hl,sub_add_sub_cancel]
  exact sub_le_sub (rk_mono (sup_le le_sup_left hu)) le_rfl

/-- Inner estimate: if the excess isn't low at an inner sample,
recover the time-one value up to small error by joining probes. -/
lemma excess_catch (hb : 0 < β) (hl : Long a M E) (hna : n*a = 1)
    (hu : ∀ i < n, u i ≤ 1+a)
    (hr : Hinge V β r) (hy : ∀ i < n, Hinge V β (y i))
    (hc : ∀ i < n, y i 1 = r 1)
    {P} (hp : ∀ i < n, y i 3 ∈ P)
    {ε} (he : 3*a/2 ≤ ε + excess V β a M E (r 0) u y n) :
    Catch (shift (r 0) (-V)) P (r 1) (β*ε) := by
  apply catch_stack hp
  let w := stack (r 0) (fun i => shift (y i 3) V) n
  have hw : w ≤ shift (r 1) V ⊔ r 0 := by
    refine stack_le _ _ le_sup_right (fun i hi => le_sup_of_le_left (shift_mono ?_ le_rfl))
    rw [←hc i hi]
    exact (hy i hi).anti zero_le_one (by norm_num)
  have hh := hr (s := 0) le_rfl zero_le_one (a := 1) ⟨zero_le_one,le_rfl⟩
  norm_num at hh
  have hchain := (gap_chain (stack_ge ..) hw).trans_eq hh
  let T := fun i => target V a M (y i)
  have hg : gain (r 0) T n ≤ n * (β * (fare a M E - credit a 3 1)) + gap w (r 0) := by
    apply (gain_via ..).trans
    refine add_le_add (gain_le _ _ fun i hi => ?_) le_rfl
    have hf := (hy i hi).finish hb.le hl zero_le_one (by norm_num : (1:ℝ) ≤ 3) le_rfl
    rw [mul_one] at hf
    exact (gap_anti_right (le_stack _ _ hi) _).trans hf
  have hlow : n * fare a M E - 1/2 + 3*a/2 - ε ≤ gain (r 0) T n / β := by
    unfold excess at he
    dsimp only [T]
    linarith only [he,tax_half hna hu]
  rw [le_div_iff₀ hb] at hlow
  have hcredit : (n:ℝ) * credit a 3 1 = 1 - 3*a/2 := by
    unfold credit; linarith only [hna, congrArg (· * a) hna]
  change gap (shift (r 1) V) w ≤ _
  linarith only [hchain,hg,hlow,congrArg (· * β) hcredit]

lemma excess_center {p : Nat.Primes} {f : Fan p} {d w} (hf : f.OK d w)
    {o : X} {R δ} (hs : Spread f o R V β δ) (hd : 0 ≤ δ)
    (hn : 2 ≤ n) (hM : 0 < M) (ha : 0 ≤ a) (hna : n*a = 1) :
    -δ/2 - n*E ≤ excess V β a M E o f.t (fun i => R (f.tip i)) n := by
  have ht := tax_half hna (fun i _ => (hf.bounds i).2.le.trans (le_add_of_nonneg_right ha))
  have hj := (le_div_iff₀' hs.pos).mpr (hs.join n hn M a hM hna)
  unfold excess fare target
  linarith only [hj,mul_le_mul_of_nonneg_left ht hd]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
