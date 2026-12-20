module
-- OAI.NumberTheory.EllipticRank: radio parameters; change packet and cell bounds to match.

public import OAI.NumberTheory.RankCircuits.Igneous.Giant

public import OAI.NumberTheory.EllipticRank.Oscillator.Radio

/-!
Information contents for the Activation packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open scoped Rack

universe u v

/-- Information content in nats under uniform measure. -/
@[internal, trop_unfold] def info (A : Obj) : ℝˢ := hlog (hcard A)

theorem info_nonneg (A : Obj) : 0 ≤ info A := by
  standardize
  cases Nat.card A with
  | zero => simp
  | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n

theorem info_prod (A : Obj.{u}) (B : Obj.{v})
    [fa : HFinite A] [fb : HFinite B] [na : Nonempty A] [nb : Nonempty B] :
    info (A ×ᵢ B) = info A + info B := by
  standardize with fa fb na nb
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul]
  · exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem info_array (A : Obj.{u}) (B : Obj.{v}) [fa : HFinite A] [fb : HFinite B] :
    info (A ⟶ᵢ B) = hcard A * info B := by
  standardize with fa fb
  classical
  let := Fintype.ofFinite A; let := Fintype.ofFinite B
  simp [Nat.card_eq_fintype_card,Real.log_pow]

theorem info_zmod (n : ℕˢ) [NeZero n] :
    info (HZMod n) = hlog n := by
  have pn := NeZero.ne n
  standardize with pn
  let : NeZero n := ⟨pn⟩
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem info_grid (n : ℕˢ) [NeZero n] :
    info (EC.HGrid n) = 2 * hlog n := by
  rw [info,EC.HGrid.card n (NeZero.ne _)]
  standardize
  simp [Real.log_pow]

variable (E : EC.Env)

theorem radix_mass : (radix E : ℝˢ) = primeBase E := by standardize; rfl

theorem info_marks : info (Marks E) = m * hlog (master E) := by
  rw [Marks,info_array,info_zmod,master_cast]
  rw [← markerCount_cast]
  standardize
  simp

theorem info_bits : info (Bits E) = hcard Bit * primeLog E := by
  rw [Bits,info_array,info_zmod,radix_mass,primeLog]

theorem info_letter (i : Level) : info (Letter E i) = 2*hlog (side E i) := by
  rw [Letter,info_grid,side_cast]

theorem info_dummy : info (Dummy E) = 48 * hlog (step E) := by
  rw [Dummy,info_zmod, ← step_cast]
  standardize; simp [Real.log_pow]

theorem info_packet : info (Packet E) =
    info (Marks E) + (info (Bits E) +
      (info (Letters E) + (info (Dummy E) + info (Annex E)))) := by
  rw [← info_prod (Dummy E), ← info_prod (Letters E),
    ← info_prod (Bits E), ← info_prod (Marks E)]
  standardize; rfl

private theorem pi_bound_std {I : Type} {X : I → Type}
    [Finite I] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ℝ}
    (h : ∀ i, Real.log (Nat.card (X i)) ≤ b) :
    Real.log (Nat.card (∀ i, X i)) ≤ Nat.card I * b := by
  classical
  let := Fintype.ofFinite I
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (by
    intros; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem info_letters_bound : info (Letters E) ≺ Q 451 := by
  have l (r : Row) : info (Letter E (rowLevel r)) ≤ Q 201 := by
    rw [info_letter]; trop
  have upper : info (Letters E) ≤ hcard Row * Q 201 := by
    standardize with l
    exact pi_bound_std l
  rw [row_card,hnatCast_mul,hnatCast_mul] at upper
  norm_num at upper
  trop [info_nonneg (Letters E)]

theorem info_bits_bound : info (Bits E) ≺ Q 500 ^ 8 := by
  have n : (hcard Bit : ℝˢ) = slotCount * maskCount * batchCount * 2 := by
    standardize
    simp [mul_assoc]
  rw [info_bits,n]
  trop

open Radio

theorem fin_card (n : ℕˢ) : hcard (HFin n) = n := by standardize; simp

theorem info_packet_bound : info (Packet E) ≺ Q 891 := by
  rw [info_packet, Annex, info_prod, info_marks, info_dummy, Soundings,
    info_array (HFin Radio.echoes), info_zmod, master_cast, fin_card]
  trop [info_bits_bound E,info_letters_bound E]

theorem info_pow_two (n : ℕˢ) : info (HFin (2 ^ n)) = n * hlog 2 := by
  standardize; simp [Real.log_pow]

theorem info_bank : info Bank = Radio.slips * ((flips * hlog 2) * 4) := by
  rw [Bank, info_array, info_prod, info_prod, fin_card, Coin, info_pow_two]
  ring

theorem info_feed : info (Feed E) ≺ Q 1101000 := by
  rw [Feed, info_prod, info_bank]
  trop [hlog_two,info_packet_bound E]

theorem info_stock_eq :
    info (Feedstock E) = info (Feed E) + rooms * info (Feed E) := by
  rw [← show hcard (HFin rooms) = rooms from fin_card _, ← info_array, ← info_prod]
  standardize; rfl

theorem info_stock : info (Feedstock E) ≺ Q 1200000 := by
  rw [info_stock_eq]; trop [hlog_two,info_feed E]

theorem wordLength_eq :
    wordLength E = hnceil
      ((aepBatch : ℝˢ) * (info (Feedstock E) / hlog 2) + hsqrt aepBatch) := by
  standardize; rfl

private theorem ceil_add_one {x : ℝˢ} (h : 0 ≤ x) : (hnceil x : ℝˢ) ≤ x + 1 := by
  standardize with h; exact (Nat.ceil_lt_add_one h).le

theorem wordLength_bound : (wordLength E : ℝˢ) ≺ Q 1401000 := by
  have p : 0 ≤ (aepBatch : ℝˢ) * (info (Feedstock E) / hlog 2) + hsqrt aepBatch := by
    trop [hlog_two,info_nonneg (Feedstock E)]
  have n : 0 ≤ (wordLength E : ℝˢ) := by standardize; positivity
  rw [wordLength_eq] at *
  trop [hlog_two,ceil_add_one p,info_stock E]

theorem info_reel : info (Radio.Reel E) ≺ Slack 689000000 := by
  have b : info XTR.Bit = hlog 2 := by standardize; simp
  rw [Radio.Reel, XTR.Lane, info_array, info_prod, XTR.Packet, info_array, b,
    Button, fin_card, fin_card]
  trop [hlog_two,wordLength_bound E]

theorem info_pod : info (Pod E) ≺ Slack 688000000 := by
  rw [show info (Pod E) = info (Dirt ×ᵢ Radio.Reel E) by standardize; rfl, info_prod,
    Dirt, info_pow_two]
  trop [hlog_two,info_reel E]

theorem info_registry : info (Registry E) ≺ Q 502 := by
  rw [Registry, GridM, info_array, info_grid, master_cast]
  have axis : (hcard Axis : ℝˢ) = hcard Row * (hcard Col : ℝˢ) := by
    standardize; rw [Nat.card_prod,Nat.cast_mul]
  have rn : 0 ≤ (hcard Row : ℝˢ) := by standardize; positivity
  have cn : 0 ≤ (hcard Col : ℝˢ) := by standardize; positivity
  trop [row_card_bound, col_card_bound]

theorem info_cell : info (Cell E) ≺ Slack 687000000 := by
  rw [Cell, info_prod]; trop [info_registry E,info_pod E]

theorem card_limits_step (i : ℕ) (A : Obj) [fa : HFinite A] [na : Nonempty A]
    (h : info A ≤ Slack i) :
    1 ≤ (hcard A : ℝˢ) ∧ (hcard A : ℝˢ) ≤ Cloud i := by
  unfold Cloud
  standardize with fa na h
  exact ⟨by exact_mod_cast Nat.card_pos (α:=A), (Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr Nat.card_pos)).mp h⟩

theorem info_testable {A : Obj} [HFinite A] [Nonempty A] (h : info A ≤ Slack 1) :
    Testable A := by
  rw [testable_iff_card]; trop [card_limits_step _ A h]

instance : Testable (Packet E) :=
  info_testable (by trop [info_packet_bound E])

instance : Testable (Marks E) :=
  info_testable (by trop [info_marks E])

instance : Testable (Bits E) :=
  info_testable (by trop [info_bits_bound E])

instance : Testable (Letters E) :=
  info_testable (by trop [info_letters_bound E])

instance : Testable (Dummy E) :=
  info_testable (by trop [info_dummy E])

instance : Testable (GridM E) :=
  info_testable (by rw [GridM,info_grid,master_cast]; trop)

instance : Testable (HZMod (masterN E)) :=
  info_testable (by rw [info_zmod,master_cast]; trop)

instance : Testable (Registry E) :=
  info_testable (by trop [info_registry E])

instance : Testable (Pod E) :=
  info_testable (by trop [info_pod E])

instance : Testable Dirt :=
  info_testable (by trop [info_pow_two dirty,hlog_two])

instance : Testable Coin :=
  info_testable (by trop [info_pow_two flips,hlog_two])

instance : Testable Bank :=
  info_testable (by trop [info_bank,hlog_two])

instance : Testable (Feedstock E) :=
  info_testable (by trop [info_stock E])

instance : Testable (Radio.Reel E) :=
  info_testable (by trop [info_reel E])

end OAI.NumberTheory.RankCircuits.Ramp
