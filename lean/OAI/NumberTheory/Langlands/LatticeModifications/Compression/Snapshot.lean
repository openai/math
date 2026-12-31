module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PanelCarry
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Budget

/-!
# Approximate panels

A `Snapshot` is a panel at a moved lattice and with corrected message.
Here we give uniform polynomial-budget estimates:
* the panel target approximates compression, with the right length;
* activation cost is rapidly small (if log message size polynomial).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN

structure Snapshot (ι B : Type) [Fintype ι] (M : Lab finiteKit) where
  p : Panel ι B M
  A : V ι ≃ₗ[ℝ] V ι
  corrected : M → G ι B

namespace Snapshot

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}

variable (s : Snapshot ι B M) (m : Msg ι B M) (J : Mark ι B D)

abbrev msg := {m with m := s.corrected}
abbrev mark := J.push s.A (.refl B)

abbrev target (T : ℝ) (x : State H D.lab) := s.p.target (s.mark J) T x

def discrepancy : ℝ :=
  (FinLaw.unif M).expect fun v =>
    ‖scaled m.σ ((s.corrected v).1 - s.A (m.m v).1)‖

structure Accurate (b : Budget) : Prop where
  msg : m.Valid
  mark : J.Valid
  panel : s.p.Valid (s.msg m) (s.mark J)
  square : s.p.b.Squares b.δ
  box : s.p.b.Good b.δ
  near : NearId m.σ s.A b.δ
  dim : (Nat.card ι : ℝ) ≤ b.L ^ 2
  close : s.discrepancy m ≤ 4 * b.L * b.δ
  small : b.δ ≤ 1 / 2

/-! Error scales. -/
variable (b : Budget)

/-- Boundary carries. -/
def wrap : ℝ := 1292 * (b.L ^ 2 + 1) * b.δ ^ (1 / 3:ℝ)

/-- Perturbation for readouts. -/
def perturb : ℝ :=
  realC * (b.L ^ 2 + 1) *
    (2 * b.δ ^ (1 / 16:ℝ) + (4 * b.L * b.δ) ^ (1 / 3:ℝ))

def radius : ℝ := perturb b + wrap b

/-- Thermal calibration. -/
def heatLoss : ℝ := thermalC * (b.L ^ 2 + 1) * b.δ ^ (1 / 16:ℝ)

def lenError : ℝ := heatLoss b + b.L ^ 2 * (2 * b.δ)

/-- We estimate cost for log message size at most L¹⁶.
Panel noise log size is then bounded by the same. -/
def charge : ℝ := wrap b * b.L ^ 8

def allowance : ℝ := b.L ^ 8 + √(charge b)

def bill : ℝ :=
  charge b + perturb b * (2 * allowance b + perturb b) + 2 * heatLoss b

open Budget

lemma tiny_wrap : Tiny wrap :=
  (tiny_δ.rpow _).mul_left ((Tame.const _).mul ((tame_pow _).add (.const _)))

lemma tiny_perturb [RealAPI] : Tiny perturb :=
  (((tiny_δ.rpow _).const_mul _).add
    ((tiny_δ.mul_left ((Tame.const _).mul tame_L)).rpow _)).mul_left
      ((Tame.const _ (zero_le_one.trans one_le_realC)).mul ((tame_pow _).add (.const _)))

lemma tiny_radius [RealAPI] : Tiny radius := tiny_perturb.add tiny_wrap

lemma tiny_heatLoss [ThermalAPI] : Tiny heatLoss :=
  (tiny_δ.rpow _).mul_left
    ((Tame.const _ (zero_le_one.trans one_le_thermalC)).mul ((tame_pow _).add (.const _)))

lemma tiny_lenError [ThermalAPI] : Tiny lenError :=
  tiny_heatLoss.add ((tiny_δ.const_mul _).mul_left (tame_pow _))

lemma tiny_charge : Tiny charge := tiny_wrap.mul_right (tame_pow _)

lemma tame_allowance : Tame allowance := (tame_pow _).add tiny_charge.sqrt.tame

lemma tiny_bill [RealAPI] [ThermalAPI] : Tiny bill :=
  (tiny_charge.add (tiny_perturb.mul_right
    (((Tame.const _).mul tame_allowance).add tiny_perturb.tame))).add (tiny_heatLoss.const_mul _)

namespace Accurate

variable {s m J b} {w T : ℝ} {x : State H D.lab}
  (h : s.Accurate m J b)
  (g : Good H w) (cap : Caps D x 0 T)

include h

lemma dim_cost : dimCost ι ≤ b.L ^ 2 + 1 := by unfold dimCost; gcongr; exact h.dim

lemma wrap_bound (hp : 0 ≤ T) (w : ℝ) :
    1292 * dimCost ι * b.δ ^ (1 / 3:ℝ) * T * √w ≤ wrap b * T * √w := by
  have := b.δ_pos
  unfold wrap
  gcongr; exact h.dim_cost

include g cap

lemma ok : OK w m J T x := ⟨g, h.msg, h.mark, cap⟩

lemma corrected : OK w (s.msg m) (s.mark J) T x :=
  ⟨g, h.panel.msg, h.panel.mark, cap⟩

section Radius
variable [Subsingleton B] [RealAPI]
  {Z : Type} [MetricSpace Z] [Nonempty Z] [CompleteSpace Z]

lemma readout {P : Readout H M Z} (hp : IsProbe H T M P)
    {a : Catalyst ι B} (ha : s.p.Blessed (s.msg m) (s.mark J) a) :
    dist (observe P m J T x) (P ((s.p.stage a).input (s.msg m) (s.mark J) T x))
      ≤ perturb b * T * √w := by
  have h' : OK w (m.push s.A (.refl B)) (s.mark J) T x :=
    ⟨g, h.msg.push .., h.panel.mark, cap⟩
  have h1 := (RealAPI.laws.2 (h.ok g cap) hp).transport s.A (.refl B)
    b.δ_pos.le h.small h.near
  have h2 := (RealAPI.laws.2 h' hp).message (s.msg m) rfl rfl
    (fun _ => Subsingleton.elim ..) h.close
  have h3 := (RealAPI.laws.2 (h.corrected g cap) hp).stage
    (h.panel.base ha).1 b.δ_pos.le b.δ_le h.box
  have := cap.le
  have := b.δ_pos
  have := b.pos
  have := one_le_realC
  unfold perturb
  refine ((dist_triangle4 ..).trans (add_le_add (add_le_add h1 h2) h3)).trans ?_
  apply le_trans (le_of_eq (show _ = realC * dimCost ι *
    (2 * b.δ ^ (1 / 16:ℝ) + (4 * b.L * b.δ) ^ (1 / 3:ℝ)) * T * √w from by ring))
  gcongr; exact h.dim_cost

variable [ReadAPI] [ReadingComparisonResults]

lemma near_target :
    dist (compress m J T x) (s.target J T x) ≤ radius b * T * √w := by
  obtain ⟨a, ha⟩ := h.panel.exists_fine
  have h1 := h.readout g cap (ReadAPI.extract_ok g cap.le M) ha
  have h2 := (h.panel.finite g cap b.δ_pos.le b.δ_le h.square ha).1
  rw [radius, add_mul, add_mul]
  exact (dist_triangle ..).trans (add_le_add h1 (h2.trans (h.wrap_bound cap.le _)))

end Radius

section Length
variable [Finite B]
omit g cap

/-- Log count at the side grid against volume, with original blur. -/
lemma side_count (K : ML ι B) [IsML K]
    (hk : K.push s.A (.refl B) ≤ s.p.b.outer m.σ B) :
    |Real.log ((K.push s.A (.refl B)).relIndex (s.p.b.outer m.σ B))
        + s.p.b.logBins - volumeTerm m K|
      ≤ b.L ^ 2 * (2 * b.δ) := by
  have sp := Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => h.msg.pos i)
  have r : 0 < K.vol / ∏ i, m.σ i := div_pos (IsML.vol_pos _) sp
  have bp : 0 < (Nat.card s.p.b.Bin : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have he : (((K.push s.A (.refl B)).relIndex (s.p.b.outer m.σ B) : ℝ)
      * Nat.card s.p.b.Bin) =
      |((LinearEquiv.det s.A : ℝ))| * (K.vol / ∏ i, m.σ i) := by
    rw [←mul_div_assoc, ←IsML.vol_push K s.A (.refl B),
      vol_relIndex_grid (s.p.b.side_pos h.msg.pos) hk, s.p.b.prod_side]
    rw [←mul_assoc, mul_div_cancel_right₀ _ sp.ne']
  have idx := pos_of_mul_pos_left (he.symm ▸ mul_pos (abs_pos.mpr (Units.ne_zero _)) r)
    bp.le
  rw [←Box.log_card_bin, ←Real.log_mul idx.ne' bp.ne', he, volumeTerm,
    Real.log_mul (abs_ne_zero.mpr (Units.ne_zero _)) r.ne', add_sub_cancel_right]
  have := b.δ_pos
  exact (h.near.log_det_abs h.msg.pos this.le h.small).trans
    (mul_le_mul_of_nonneg_right h.dim (by positivity))

variable [ThermalAPI]

omit [Finite B] in
lemma heatLoss_bound : thermalC * dimCost ι * b.δ ^ (1 / 16:ℝ) ≤ heatLoss b := by
  have := one_le_thermalC
  have := b.δ_pos
  unfold heatLoss
  gcongr; exact h.dim_cost

include g cap

lemma length :
    |lon (s.target J T x) - calLen w m J T x| ≤ lenError b * T * w := by
  let := g.control
  have := h.mark.lattice
  obtain ⟨R, P, e, he⟩ := h.panel.covers.exists_chart h.panel.mark
  have h1 : |Real.log (Nat.card R) + s.p.b.logBins - volumeTerm m J.J| ≤ b.L ^ 2 * (2 * b.δ) := by
    rw [he.card h.panel.covers]
    exact h.side_count J.J h.panel.le
  have h2 := (g.thermal.length _ s.p.smooth b.δ_pos.le b.δ_le h.box cap.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.heatLoss_bound cap.le) g.pos.le)
  rw [target, Panel.target, lon_push, lon_tens, ←lon_push e, he.push_signal cap,
    lon_tens, lon_tens, lon_anchor, lon_zero, g.rate, calLen, backLen, lenError]
  have := cap.le
  have := g.pos
  exact abs_le.mpr ⟨by
    linear_combination (abs_le.mp h2).1 + T * w * (abs_le.mp h1).1, by
    linear_combination (abs_le.mp h2).2 + T * w * (abs_le.mp h1).2⟩

end Length

section Bill

omit h g cap in
private lemma red_le {r f R P Q : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ T)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : r ^ 2 ≤ T ^ 2 * R / 4 + T * f) (hr : R ≤ w * P ^ 2) (hf : f ≤ Q * T * w) :
    r ≤ (P + √Q) * T * √w := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, add_sq, Real.sq_sqrt hw, Real.sq_sqrt hq]
  have p : 0 ≤ P ^ 2 * T ^ 2 * w := by positivity
  have q : 0 ≤ 2 * P * √Q * T ^ 2 * w := by positivity
  linear_combination h + T ^ 2 / 4 * hr + T * hf + 3 / 4 * p + q

omit h g cap in
private lemma jump {r r' e a : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ T)
    (he : 0 ≤ e) (hr' : 0 ≤ r')
    (h : r ≤ a * T * √w) (h' : |r' - r| ≤ e * T * √w) :
    r' ^ 2 - r ^ 2 ≤ e * (2 * a + e) * T ^ 2 * w := by
  have p := pow_le_pow_left₀ hr' (sub_le_iff_le_add.mp (abs_le.mp h').2) 2
  linear_combination p + 2 * e * T * √w * h + (e * (2 * a + e) * T ^ 2) * Real.sq_sqrt hw

variable [Subsingleton B] [ReadingComparisonResults]
  (logM : Real.log (Nat.card M) ≤ b.L ^ 16)
  {a : Catalyst ι B} (ha : s.p.Blessed (s.msg m) (s.mark J) a)
include logM ha

omit [Subsingleton B] in
lemma charge_bound :
    deficit T ((s.p.stage a).input (s.msg m) (s.mark J) T x) ≤ charge b * T * w := by
  have noise : Nat.card s.p.b.noise.lab ≤ Nat.card M := by
    classical
    apply Nat.card_le_card_of_surjective (s.p.k)
    intro n
    obtain ⟨u⟩ := (inferInstance : Nonempty s.p.U)
    obtain ⟨v, hv⟩ := s.p.e.surjective (0, n, u)
    exact ⟨v, by rw [Panel.k, hv]⟩
  have rate : √(rate H s.p.b.noise.lab) ≤ √w * b.L ^ 8 := by
    rw [g.rate, Real.sqrt_mul g.pos.le]
    gcongr
    apply Real.sqrt_le_iff.mpr
    exact ⟨pow_nonneg b.pos.le _, by
      rw [←pow_mul]
      exact (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast noise)).trans logM⟩
  have p := (h.panel.finite g cap b.δ_pos.le b.δ_le h.square ha).2
  have := tiny_wrap.nonneg b
  have := cap.le
  refine (le_abs_self _).trans (p.trans ((mul_le_mul (h.wrap_bound cap.le w) rate
    (Real.sqrt_nonneg _) (by positivity)).trans ?_))
  unfold charge
  linear_combination (wrap b * b.L ^ 8 * T) * Real.sq_sqrt g.pos.le

variable [ActAPI] [RealAPI] [ReadAPI] [RayAPI] [ThermalAPI]

omit [ThermalAPI] in
lemma jump_bound :
    red m J T x ^ 2 -
        reduced T ((s.p.stage a).input (s.msg m) (s.mark J) T x) ^ 2 ≤
      perturb b * (2 * allowance b + perturb b) * T ^ 2 * w := by
  refine jump g.pos.le cap.le (tiny_perturb.nonneg b)
    (h.ok g cap).calib.red_nonneg ?_ (h.readout g cap (ReadAPI.reduced_ok g cap.le M) ha)
  refine red_le g.pos.le cap.le (pow_nonneg b.pos.le _) (tiny_charge.nonneg b)
    ((h.panel.base ha).1.reduced_sq_le (h.corrected g cap)) ?_
    (h.charge_bound g cap logM ha)
  rw [g.rate, ←pow_mul]
  exact mul_le_mul_of_nonneg_left logM g.pos.le

omit ha in
lemma cost_le : cost m J T x ≤ bill b * T * w := by
  have cal := (h.ok g cap).calib
  rcases cap.le.eq_or_lt with ht|ht
  · subst T
    rw [(cal.zero rfl).2.2, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ := h.panel.exists_fine
  have st := (h.panel.base ha).1
  have hh := h.corrected g cap
  have jump := h.jump_bound g cap logM ha
  rw [cal.reduced, ActAPI.reduced_sq cap.le, st.norm_input hh, st.lon_input hh,
    calSq, calLen, Compression.cal, backLen, Box.netSq, Box.netLen] at jump
  have loss := mul_le_mul_of_nonneg_right h.heatLoss_bound g.pos.le
  have len := (abs_le.mp ((Box.debtLen_est g b.δ_pos.le b.δ_le h.box).trans loss)).2
  have sq := (abs_le.mp ((Box.debtSq_est g h.msg st.supports b.δ_pos.le b.δ_le h.box).trans loss)).1
  apply (mul_le_mul_iff_right₀ ht).mp
  unfold bill
  linear_combination jump + T * (h.charge_bound g cap logM ha) + T ^ 2 * len + T ^ 2 * sq

end Bill
end Accurate
end Snapshot
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
