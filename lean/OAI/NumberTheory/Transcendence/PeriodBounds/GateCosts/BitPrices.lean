module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ControlledPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitConstants
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuquartEstimate

/-!
# Quote the bit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL Shear

namespace Low

def half (k a : ℝ) := Real.exp (-(a/2)*k)

lemma double (k a) : half k a * half k a = Real.exp (-a*k) := by
  rw [half, ← Real.exp_add]
  ring_nf

lemma priced (F : ThermalInput) (n : ℕ) (R a : ℝ) :
    √(2^n) * F.k * (width R * Real.exp (-(a/2) / width R)) ≤
    price R a / 24 * F.unit n := by
  rw [mul_assoc,step_cost F]
  apply mul_le_mul_of_nonneg_right _ (F.unit_pos _).le
  have := F.k_pos
  rw [← mul_assoc,div_mul_cancel₀ _ this.ne']
  have := width_big R
  rw [show -(a/2)/width R = -s R * a by unfold s; field_simp,
    show price R a / 24 = 2 * (width R * Real.exp (-s R * a)) by rw [price,C]; ring]
  gcongr
  rw [Real.sqrt_le_iff]; norm_num

lemma change_rate {d : ℝ} (h : 0 < d) (hd : d ≤ 1) (R : ℝ) (F : ThermalInput) :
    ∃ a, 0 ≤ a ∧ d = Real.exp (-a * F.k) ∧ price R a = C R * d ^ (s R / F.k) := by
  have := F.k_pos
  refine ⟨-(Real.log d / F.k),neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h.le hd) this.le),?_,?_⟩
  · rw [neg_neg,div_mul_cancel₀ _ this.ne',Real.exp_log h]
  rw [price,Real.rpow_def_of_pos h]
  ring_nf

lemma rate_pos (F : ThermalInput) (R) : 0 < s R / F.k := div_pos (s_pos R) F.k_pos

lemma rate_le (F : ThermalInput) (R) : s R / F.k ≤ 1 :=
  (div_le_one F.k_pos).mpr ((s_le R).trans F.k_one)

end Low

variable {F : ThermalInput} {n : ℕ} {X : Safe F.b.arch}
  {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

/-- Base joint price for two temperatures. -/
def Quote (hot cold : S (F.page n Bit)) (R : ℝ) :=
  ∀ a : ℝ, 0 ≤ a → ∀ r : OffDiagonal,
    let t := withBit (withBit hot hot) cold
    dist (run (ride F n (additive r.ne (Low.half F.k a))) t) t ≤
      Low.price R a / 24 * F.unit n

local notation "Λ" => Lane F n X

variable [IsometricGates S] {x : S X} {hot cold : S (F.page n Bit)} {R a : ℝ}

lemma Quote.bit (p : Quote hot cold R) (ha : 0 ≤ a)
    {c d : Λ → ℝ}
    (hc : Paid x cold (fun z => diag (tick 0 (c z))) 0)
    (hd : Paid x cold (fun z => diag (tick 0 (d z))) 0)
    {f : Λ → ℂ} (hs : Split (Real.exp (-a*F.k)) c d f)
    {i j} (h : i ≠ j) :
    Paid x hot (fun z => additive h (f z)) (Low.price R a) := by
  rw [← Low.double] at hs
  exact (bit_pay (p a ha) hc hd hs h).enlarge (by apply le_of_eq; ring)

lemma Quote.shear (p : Quote hot cold R) (ha : 0 ≤ a)
    {I : Type} (m : Λ → I)
    (ctrl : ∀ c : I → ℝ,
      run (glide (mail fun z => diag (tick 0 (c (m z))))) (x ⊠ cold) = x ⊠ cold)
    {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ Real.exp (-a*F.k))
    {i j} (h : i ≠ j) :
    Paid x hot (fun z => additive h (f (m z))) (Low.price R a) := by
  obtain ⟨c,d,s⟩ := splits (Real.exp_pos _) hf
  have k (t : I → ℝ) : Paid x cold (fun z => diag (tick 0 (t (m z)))) 0 :=
    Paid.free (float_mail_unitary fun _ => (tick_su ..).1) (ctrl t)
  exact p.bit ha (k c) (k d) (fun z => s (m z)) h

lemma Quote.swift (p : Quote hot cold R)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {ghost : S (F.page n Q)}
    (ctrl : ExactKeys (x ⊠ cold)) (free : Haar (withBit ghost hot)) :
    GatePriceControl x ghost hot (Low.C R) (Low.s R / F.k) where
  C0 := (Low.C_pos _).le
  r0 := Low.rate_pos ..
  free _ := free.paid
  bit {d} hd hd' {f} hf {_ _} h := by
    rcases hd.eq_or_lt with rfl|hd
    · rw [Real.zero_rpow (Low.rate_pos F R).ne',mul_zero]
      exact Paid.unit fun z => by rw [norm_le_zero_iff.mp (hf z),additive_zero]
    obtain ⟨a,ha,e,ep⟩ := Low.change_rate hd hd' R F
    rw [← ep]
    exact p.shear ha id (fun _ => (ctrl.paid fun _ => (tick_su ..).1).moves)
      (fun z => (hf z).trans_eq e) h

lemma quote_mk (p : ∀ a : ℝ, 0 ≤ a → ∀ r : OffDiagonal,
    dist (run (flick F n r (Low.half F.k a)) (withBit hot hot ⊠ cold))
      (withBit hot hot ⊠ cold) ≤
      √(2^n) * F.k * (Low.width R * Real.exp (-(a/2) / Low.width R))) :
    Quote hot cold R := by
  intro a ha r
  have v := p a ha r
  rw [flick,run_seq,run_seq] at v
  dsimp only [withBit]
  rw [← dist_run (invG (F.zipG n Quart Bit)), run_inv]
  exact v.trans (Low.priced ..)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
