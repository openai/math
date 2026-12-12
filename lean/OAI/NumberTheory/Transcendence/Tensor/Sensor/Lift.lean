module

public import OAI.NumberTheory.Transcendence.Tensor.Sensor.RawPrice
public import OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# The single-gate sensor lift

We use a Laurent catalyst. This changes the construction of §S (paper 1)
and avoids a lower bound on an auxiliary product length for amortizing
a catalyst. Here the catalyst itself costs — and refunds — just one
W-to-C wire of alphabet X (up to O(1)).

Write x,w for X-labels. An added BC wire checks

    add xB wB = add xC wC.

On the ideal this forces xC = xW (using preservation of w). We want
also xW = xB; then necessarily all w match. Use catalyst wire
ends kW, kC ∈ X. Send both

    kW (from W), kC + xC (from C)

to B, where this time + is *integer* addition (enumerate X).
Check kW + xB = kC + xC. Then the sum of local exponents

    (xW² + 2*xW*kW) - 2*xC*(kC+xC) + xB²

on the ideal is (xW−xB)². Thus we can degenerate to exactly the
product of shared labels (including kW = kC), and compare prices by
the Laurent multiplicity theorem. Importantly, the degeneration
is priced on arbitrary raw tensors where the exponents need not be
nonnegative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox _root_.OAI.NumberTheory.Transcendence.Tensor.Dual Classical

variable (t : Target)

/-! ## Lifted layout -/

abbrev Full :=
  (t.I × t.I) × (t.X × t.X × t.X) × (t.Y × t.Y) ×
    (t.X × t.X × t.X) × (t.Y × t.Y) × (t.X × t.X)

def full : Layout Plane t.Full :=
  (Layout.wire siteA siteC _).prod <|
  (Layout.triple siteA siteC t.siteB _).prod <|
  (Layout.wire siteA t.siteB _).prod <|
  (Layout.triple t.siteW siteC t.siteB _).prod <|
  (Layout.wire t.siteW siteC _).prod <|
  Layout.wire t.siteW siteC _

namespace Full
variable {t} (u : t.Full)

abbrev iA := u.1.1
abbrev iC := u.1.2
abbrev wA := u.2.1.1
abbrev wC := u.2.1.2.1
abbrev wB := u.2.1.2.2
abbrev hA := u.2.2.1.1
abbrev hB := u.2.2.1.2
abbrev xW := u.2.2.2.1.1
abbrev xC := u.2.2.2.1.2.1
abbrev xB := u.2.2.2.1.2.2
abbrev yW := u.2.2.2.2.1.1
abbrev yC := u.2.2.2.2.1.2
abbrev kW := u.2.2.2.2.2.1
abbrev kC := u.2.2.2.2.2.2

def aligned : Prop :=
  u.iA = u.iC ∧ (u.wA = u.wC ∧ u.wA = u.wB) ∧ u.hA = u.hB ∧
    (u.xW = u.xC ∧ u.xW = u.xB) ∧ u.yW = u.yC ∧ u.kW = u.kC

end Full

open Full

theorem at_iA : t.full.At siteA iA := fun _ _ r => r.1.1 rfl
theorem at_iC : t.full.At siteC iC := fun _ _ r => r.1.2 rfl
theorem at_wA : t.full.At siteA wA := fun _ _ r => r.2.1.1 rfl
theorem at_wC : t.full.At siteC wC := fun _ _ r => r.2.1.2.1 rfl
theorem at_wB : t.full.At t.siteB wB := fun _ _ r => r.2.1.2.2 rfl
theorem at_hA : t.full.At siteA hA := fun _ _ r => r.2.2.1.1 rfl
theorem at_hB : t.full.At t.siteB hB := fun _ _ r => r.2.2.1.2 rfl
theorem at_xW : t.full.At t.siteW xW := fun _ _ r => r.2.2.2.1.1 rfl
theorem at_xC : t.full.At siteC xC := fun _ _ r => r.2.2.2.1.2.1 rfl
theorem at_xB : t.full.At t.siteB xB := fun _ _ r => r.2.2.2.1.2.2 rfl
theorem at_yW : t.full.At t.siteW yW := fun _ _ r => r.2.2.2.2.1.1 rfl
theorem at_yC : t.full.At siteC yC := fun _ _ r => r.2.2.2.2.1.2 rfl
theorem at_kW : t.full.At t.siteW kW := fun _ _ r => r.2.2.2.2.2.1 rfl
theorem at_kC : t.full.At siteC kC := fun _ _ r => r.2.2.2.2.2.2 rfl

/-- Shared-label target. -/
def gold : t.Full → ℂ :=
  tmul (wire _ _) <| tmul (triple _ _) <| tmul (wire _ _) <|
    tmul (triple _ _) <| tmul (wire _ _) <| wire _ _

theorem gold_apply (u : t.Full) :
    t.gold u = if u.aligned then 1 else 0 := by
  simp only [gold, tmul_apply, triple, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr Iff.rfl rfl rfl

def standard : ℝ :=
  2 * t.bitI + (2 + t.γ) * t.bitX + (1 + t.γ) * t.bitY +
    3 * (1 + t.γ) * (2 * t.bitX + t.bitY)

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem isTarget : IsTarget t.full t.gold t.standard := by
  have := h.idle
  have := h.read
  have := h.swap
  have g :=
    (IsTarget.wire siteA siteC t.I).prod <|
    (IsTarget.triple siteA siteC t.siteB t.X).prod <|
    (IsTarget.wire siteA t.siteB t.Y).prod <|
    (IsTarget.triple t.siteW siteC t.siteB t.X).prod <|
    (IsTarget.wire t.siteW siteC t.Y).prod <|
    IsTarget.wire t.siteW siteC t.X
  rw [distAC, h.perimACB, dist_comm siteA, h.distBA, h.perimWCB, h.distWC,
    t.bits_I, t.bits_X, t.bits_Y] at g
  unfold full gold
  convert g using 1
  unfold standard
  ring

theorem width_full : Width t.full.supp 100 := by
  apply h.width4.subset
  rintro s ⟨x,y,h⟩
  by_contra e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
  exact h (by simp [full, Layout.wire, Layout.triple, e.1, e.2.1, e.2.2.1, e.2.2.2])

theorem card_full :
    (Fintype.card t.Full : ℝ) ≤ (2:ℝ) ^ (8 * t.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  rw [← bits_le_iff]
  simp only [Full, bits_prod, t.bits_I, t.bits_X, t.bits_Y]
  have hstate := h.state
  unfold N M at hstate
  linarith [t.bitI_nonneg, t.bitY_nonneg]

end Admissible

/-! ## Lift with Laurent weights -/

abbrev Twice := Fin (2 * Fintype.card t.X)

/-- Integer encoding of X. -/
def code (x : t.X) : ℤ := (Fintype.equivFin t.X x).val

theorem code_inj : Function.Injective t.code :=
  fun _ _ h => (Fintype.equivFin t.X).injective (Fin.ext (Int.ofNat_inj.mp h))

def plus (x y : t.X) : t.Twice :=
  ⟨(Fintype.equivFin _ x).val + (Fintype.equivFin _ y).val, by omega⟩

theorem plus_eq {x y z w : t.X} (h : t.plus x y = t.plus z w) :
    t.code x + t.code y = t.code z + t.code w := by
  simpa [code, plus] using congrArg (fun k => (k.val : ℤ)) h

namespace Full
variable {t} (u : t.Full)

def zB := t.add u.xB u.wB

def zC := t.add u.xC u.wC

def gateIndex : t.ports.Index :=
  (((u.iC, u.wC, u.yC), u.zB, u.hB), (u.iA, u.wA, u.hA), u.xW, u.yW)

def check : Prop :=
  u.zB = u.zC ∧ t.plus u.kW u.xB = t.plus u.kC u.xC

def gateOK : Prop :=
  (u.iC = u.iA ∧ u.wC = u.wA ∧ u.yC = u.yW) ∧
    u.zB = t.add u.xW u.wA ∧ u.hB = u.hA

theorem ideal_apply :
    (t.ideal ℤ).asFn u.gateIndex = if u.gateOK then 1 else 0 := by
  simp only [Gate.asFn, ideal, gateIndex, Matrix.of_apply, Prod.mk.injEq]
  exact if_congr Iff.rfl rfl rfl

def weightW : ℤ := t.code u.xW ^ 2 + 2 * t.code u.xW * t.code u.kW

def weightC : ℤ := - 2 * t.code u.xC * (t.code u.kC + t.code u.xC)

def weightB : ℤ := t.code u.xB ^ 2

def weight : ℤ := u.weightW + u.weightC + u.weightB

variable (h : t.Admissible)
include h

theorem x_eq (c : u.check) (g : u.gateOK) : u.xW = u.xC := by
  apply h.inj_left u.wC
  change t.add u.xW u.wC = u.zC
  rw [g.1.2.1, ← g.2.1, c.1]

theorem weight_eq (c : u.check) (g : u.gateOK) :
    u.weight = (t.code u.xW - t.code u.xB)^2 := by
  unfold weight weightW weightC weightB
  rw [← t.plus_eq c.2, ← u.x_eq h c g]
  ring

theorem aligned_iff :
    u.aligned ↔ u.weight = 0 ∧ u.check ∧ u.gateOK := by
  constructor
  · rintro ⟨i, ⟨wc,wb⟩, r, ⟨xc,xb⟩, y, k⟩
    have c : u.check := by
      simp [check, zB, zC, ← wb, ← wc, ← xb, ← xc, k]
    have g : u.gateOK := by simp [gateOK, zB, i, ← wb, ← wc, xb, y, r]
    exact ⟨by rw [u.weight_eq h c g, xb]; simp, c, g⟩
  · rintro ⟨e,c,g⟩
    have xc := u.x_eq h c g
    rw [u.weight_eq h c g] at e
    have xb : u.xW = u.xB := t.code_inj (sub_eq_zero.mp (sq_eq_zero_iff.mp e))
    refine ⟨g.1.1.symm, ⟨g.1.2.1.symm, ?_⟩, g.2.2.symm, ⟨xc,xb⟩, g.1.2.2.symm, ?_⟩
    · apply h.inj_right u.xB
      exact (xb ▸ g.2.1.symm : t.add u.xB u.wA = u.zB)
    · have e := t.plus_eq c.2
      rw [← xb, ← xc] at e
      exact t.code_inj (add_right_cancel e)

end Full

def laurent : LaurentLift t.ports.Index t.Full where
  row := gateIndex
  sign u := if u.check then 1 else 0
  bound u := by split <;> norm_num
  degree := weight

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem laurent_degree (u : t.Full) (hneg : t.laurent.degree u < 0) :
    t.laurent.sign u * (t.ideal ℤ).asFn (t.laurent.row u) = 0 := by
  change (if u.check then 1 else 0) * (t.ideal ℤ).asFn u.gateIndex = 0
  rw [u.ideal_apply, ite_mul, one_mul, zero_mul, ← ite_and, ite_eq_right]
  rintro ⟨c,g⟩
  change u.weight < 0 at hneg
  rw [u.weight_eq h c g] at hneg
  exact (sq_nonneg _).not_gt hneg

theorem laurent_leading :
    t.laurent.leading (fun i => (t.ideal ℤ).asFn i) = t.gold := by
  funext u
  rw [gold_apply]
  simp only [LaurentLift.leading, laurent, ideal_apply]
  push_cast
  rw [ite_mul, one_mul, zero_mul, ← ite_and, ← ite_and]
  exact if_congr (and_assoc.trans (u.aligned_iff h).symm) rfl rfl

end Admissible

/-! ## Pricing the lift -/

theorem at_zB : t.full.At t.siteB zB := by
  intro u v r
  rw [zB, zB, t.at_xB u v r, t.at_wB u v r]

theorem at_zC : t.full.At siteC zC := by
  intro u v r
  rw [zC, zC, t.at_xC u v r, t.at_wC u v r]

theorem local_gateIndex : t.full.Local t.raw gateIndex := by
  intro s u v r
  unfold gateIndex
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro rfl; dsimp; rw [t.at_iC u v r, t.at_wC u v r, t.at_yC u v r]
  · rintro rfl; dsimp; rw [t.at_zB u v r, t.at_hB u v r]
  · rintro rfl; dsimp; rw [t.at_iA u v r, t.at_wA u v r, t.at_hA u v r]
  · rintro rfl; dsimp; rw [t.at_xW u v r, t.at_yW u v r]

theorem tp_weight {z : ℂ} (hz : z ≠ 0) :
    TP t.full (fun u => z ^ u.weight) 0 := by
  have w : t.full.At t.siteW (fun u => z ^ u.weightW) := by
    intro u v r
    simp only [weightW, t.at_xW u v r, t.at_kW u v r]
  have c : t.full.At siteC (fun u => z ^ u.weightC) := by
    intro u v r
    simp only [weightC, t.at_xC u v r, t.at_kC u v r]
  have b : t.full.At t.siteB (fun u => z ^ u.weightB) := by
    intro u v r
    simp only [weightB, t.at_xB u v r]
  simpa only [weight, zpow_add₀ hz, add_zero] using (w.tp.mul c.tp).mul b.tp

/-- Cost for the check (send three labels to B). -/
def extra : ℝ :=
  dist siteC t.siteB * bits t.Z +
    dist t.siteW t.siteB * bits t.X + dist siteC t.siteB * bits t.Twice

theorem tp_check :
    TP t.full (fun u => (t.laurent.sign u : ℂ)) t.extra := by
  have m : t.full.At siteC (fun u => t.plus u.kC u.xC) := by
    intro u v r
    simp only [t.at_kC u v r, t.at_xC u v r]
  have b := ((t.at_zC.band_send t.siteB).prod (t.at_kW.band_send _)).prod (m.band_send _)
  have a := (t.at_zB.band.prod t.at_xB.band).prod b
  rw [add_zero, zero_add] at a
  apply a.tp_of_factors
  intro u v e
  simp only [Prod.mk.injEq] at e
  have c : u.check ↔ v.check := by
    simp only [check, e.1.1, e.1.2, e.2.1.1, e.2.1.2, e.2.2]
  exact congrArg _ (if_congr c rfl rfl : t.laurent.sign u = t.laurent.sign v)

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem bits_twice : bits t.Twice = 1 + t.bitX := by
  have := h.read
  unfold Twice
  rw [bits_eq, Fintype.card_fin, bitX]
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity)]
  simp

/-- Key comparison: the extra cost is fully covered. -/
theorem extra_le : t.extra + t.benchmark ≤ t.standard := by
  rw [extra, dist_comm siteC, h.distBC, h.distWB, t.bits_Z, t.bits_X, h.bits_twice]
  unfold benchmark baseline standard N M
  linarith [mul_le_mul_of_nonneg_left h.expansion h.slope_pos.le, h.expansion, h.slack,
    h.slope, mul_le_mul_of_nonneg_right h.slope (by linarith [h.slack] : 0 ≤ t.C)]

theorem price_transfer {T : t.ports.Index → ℂ} {p : ℝ}
    (hT : TP t.raw T (t.benchmark + p)) :
    t.laurent.Price t.full T (t.standard + p) := by
  intro z hz
  exact (((t.tp_weight hz).mul t.tp_check).mul (hT.pull t.local_gateIndex)).mono
    (by linarith only [h.extra_le])

theorem price_all (T : t.ports.Index → ℂ) :
    t.laurent.Price t.full T (t.standard + 10 * t.R) :=
  h.price_transfer (h.tp_all T)

theorem price_cheap {T X : Gate t.ports ℂ} (hT : Seam t T) (hX : LowRank t.rankBudget X) :
    t.laurent.Price t.full (Gate.asFn (T + X)) (t.standard - 1) :=
  h.price_transfer (h.tp_cheap hT hX)

/-! ## Application of Laurent multiplicity -/

omit h in
private theorem rate {R : ℝ} (hR : 5000 ≤ R) :
    1 / R ^ 5 ≤ 1 / 2 ∧
      2 * (10 * R) * (1 / R ^ 5) + 400 * √(1 / R ^ 5) ≤ 1 / 2 := by
  have rp : 0 < R := by linarith
  have a : 1 / R ^ 5 ≤ (1 / R) ^ 2 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
  have b : 1 / R ≤ 1 / 5000 := one_div_le_one_div_of_le (by norm_num) hR
  constructor
  · exact le_trans (a.trans (pow_le_pow_left₀ (by positivity) b 2)) (by norm_num)
  · calc
      _ ≤ 2 * (10 * R) * (1 / R) ^ 2 + 400 * (1 / R) :=
        add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
          (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨by positivity, a⟩) (by norm_num))
      _ = 420 * (1 / R) := by field_simp; ring
      _ ≤ _ := by linarith

private theorem coeff_bound :
    10^6 * (20 * t.L) * (10 * t.R) / 1 ≤ t.R ^ 20 * t.L := calc
  _ = 200000000 * t.R * t.L := by ring
  _ ≤ t.R ^ 19 * t.R * t.L := by
    apply mul_le_mul_of_nonneg_right _ h.L_pos.le
    apply mul_le_mul_of_nonneg_right _ h.R_pos.le
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.R_ge 19)
  _ = _ := by rw [← pow_succ]

theorem separator [LaurentMultiplicity] :
    ∃ n : ℕ, 0 < n ∧ ∃ f : (Fin n → t.ports.Index) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2:ℝ) ^ (t.R ^ 20 * t.L * n)) ∧
      splitDot f 0 (t.ideal ℤ).asFn (t.ideal ℤ).asFn ≠ 0 ∧
      ∀ a b, Atom (t.laurent.Price t.full) (20*t.L) (t.standard - 1) a →
        Atom (t.laurent.Price t.full) (20*t.L) (t.standard + 10*t.R) b →
          PairVanishes f (1/t.R^5) a b := by
  have hB : 100 ≤ 20*t.L := by linarith [h.L_ge]
  have hi : (Nat.card t.ports.Index : ℝ) ≤ (2:ℝ) ^ (20*t.L) := by
    rw [Nat.card_eq_fintype_card]
    exact h.card_index.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [h.L_pos]))
  have hx : (Nat.card t.Full : ℝ) ≤ (2:ℝ) ^ (20*t.L) := by
    rw [Nat.card_eq_fintype_card]
    exact h.card_full.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [h.L_pos]))
  have hd : 1 ≤ 10*t.R := by linarith [h.R_ge]
  obtain ⟨r₁,r₂⟩ := rate h.R_large
  have ev := LaurentMultiplicity.lift (E := t.laurent) (Y := (t.ideal ℤ).asFn)
    (w := t.standard) h.laurent_degree (by rw [h.laurent_leading]; exact h.isTarget)
    h.width_full hB hi hx zero_lt_one hd hd le_rfl h.price_all
    (by have := h.R_pos; positivity) r₁ r₂
  obtain ⟨n,hn,f,hf,ne,van⟩ := ((Filter.eventually_gt_atTop 0).and ev).exists
  refine ⟨n,hn,f,fun i => (hf i).trans ?_,ne,van⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right h.coeff_bound (Nat.cast_nonneg n))

end Admissible

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target
