module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ChargeEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Literal
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds

/-!
# Charge estimates

Applies the PeriodRelations/IteratedPeriods thermal kernel results with explicit cost bounds.
See also TensorArrays.Literal for the limit argument.
Includes adaptations from Schanuel.Presentation.VolumeLimit, Schanuel.Presentation.TotalVolume.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Tensor Matrix Filter Topology

variable (o : Wheel) {a b : PortLayout} {X : Type} [Fintype X]

namespace Speckle

variable {E : Matrix b.port a.port ℂ} {m : ℕ} {L : ℝ}

open scoped Matrix.Norms.L2Operator in
private lemma scale_on {f : ValuationType} {r : ℝ} (h : f.On E r) (c : ℂ) :
    f.On (c • E) (f.v c * r) := by
  classical
  cases f
  · rw [ValuationType.on_arch, norm_smul]
    exact mul_le_mul_of_nonneg_left (ValuationType.on_arch.mp h) (norm_nonneg _)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.smul h c

private lemma cert (h : Speckle o.fire a b E m L) (hl : 0 < L) :
    ∃ r s, TP (b.bank.prod a.bank) (vec E) r ∧ o.fire.On E (Real.exp s) ∧
      r * Real.log 2 + o.t * s ≤ charge o.t a b m L := by
  obtain ⟨c, hc⟩ := full_value o.fire (Real.log L)
  rw [Real.exp_log hl] at hc
  have k := (h.normalize hl hc).low o.t_pos
  have hn : c ≠ 0 := o.v.pos_iff.mp (hc.symm ▸ hl)
  conv => enter [1,r,1,s]; rw [← smul_inv_smul₀ hn E]
  refine ⟨_, Real.log L + fuel o.t a b m / o.t, k.tp.smul c, ?_, ?_⟩
  · rw [Real.exp_add, Real.exp_log hl, ← hc]
    exact scale_on k.op c
  · rw [mul_add, mul_div_cancel₀ _ o.t_pos.ne', charge, two_mul]
    have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith [mul_le_of_le_one_right k.nonneg this]

lemma cost [Nonempty X] (h : Speckle o.fire a b E m L) (hl : 0 < L)
    (R : Layout Plane X) (A : Matrix X b.port ℂ) :
    o.cost (R.prod a.bank) (vec (A * E)) ≤
      Real.exp (charge o.t a b m L) * o.cost (R.prod b.bank) (vec A) := by
  obtain ⟨r,s,t,p,q⟩ := h.cert o hl
  have nn : 0 ≤ o.cost (R.prod b.bank) (vec A) := by
    induction o using Wheel.split with
    | arch b => exact b.price.nonneg ..
    | frost _ b => exact b.price.nonneg ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr q) nn)
  rw [mul_comm r, mul_comm o.t s, Real.exp_add, Real.exp_mul, Real.exp_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  induction o using Wheel.split with
  | arch b => exact b.price.kernel_right t p R A
  | frost _ b => exact b.price.kernel_right t p R A

variable {g h : Gen X} {M : Matrix h.portLayout.port g.portLayout.port ℂ}

lemma total (k : Speckle o.fire g.portLayout h.portLayout M m L) (hl : 0 < L)
    (eq : g.mat = h.mat * M) :
    o.total g ≤ o.total h + Fintype.card X * charge o.t g.portLayout h.portLayout m L := by
  obtain ⟨_,_,t,p,q⟩ := k.cert o hl
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)))
  induction o using Wheel.split with
  | arch b => exact Gen.total_le b eq t p
  | frost _ b => exact Gen.total_leₚ b eq t p

lemma vol [Nonempty X] (k : Speckle o.fire g.portLayout h.portLayout M m L) (hl : 0 < L)
    (eq : g.mat = h.mat * M) :
    o.vol g ≤ o.vol h + charge o.t g.portLayout h.portLayout m L := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card X)
  rw [mul_add]
  exact k.total o hl eq

lemma on_briq [Hot] {ι : Type} (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι}
    (g h : BoundedGenerator C.mood d X)
    (s : ∀ r > 0, ∃ k : ι → ℕ, C.Polyn k ∧ ∀ᶠ i in C.U, ∃ E,
      Speckle C.fire (g.md i) (h.md i) E (k i) (Real.exp (r / C.t i)) ∧
      (g.gen i).mat = (h.gen i).mat * E) :
    g.scroll.lat C ≤ h.scroll.lat C := by
  rw [← shift_zero (h.scroll.lat C), ← AmbientLattice.arrow_one_iff]
  apply Scroll.arrow_speckle
  intro r hr
  obtain ⟨k,a,b⟩ := s r hr
  refine ⟨k,a,b.mono ?_⟩
  rintro i ⟨E,hE,e⟩
  refine ⟨E,hE,show (g.gen i).pp.Action (h.gen i).pp 1 E from fun v x hv => ?_⟩
  rw [PP.sol_pp, one_mulVec, mulVec_mulVec, ← e]
  exact (PP.sol_pp ..).mp hv

end Speckle

@[simp] lemma charge_one (t : ℝ) (a b : PortLayout) (m : ℕ) :
    charge t a b m 1 = 2 * fuel t a b m := by simp [charge]

namespace Clay

variable (c : Clay) (s t : c.Ink)

lemma retag (f : ValuationType) :
    ∃ E, Speckle f s.portLayout t.portLayout E (c.number * c.number) 1 ∧
      (s.stack c.g).mat = (show Matrix (Sigma c.V) t.portLayout.port ℂ from (t.stack c.g).mat) * E := by
  classical
  obtain ⟨E,h,k⟩ :=
    ((c.tinted_one (f := f) le_rfl).coated (by norm_num)).realize s t
  exact ⟨E,h,by rw [k, Matrix.one_mul]⟩

variable (A : Matrix X c.Var ℂ) (ha : Surj A)

lemma panel_reward :
    o.total (c.panel s A ha) ≤ o.total (c.panel t A ha) +
      Fintype.card X * (2 * fuel o.t s.portLayout t.portLayout (c.number * c.number)) := by
  obtain ⟨E,h,k⟩ := c.retag s t o.fire
  rw [← charge_one]
  refine Speckle.total o h (by norm_num) ?_
  exact (congrArg (A * ·) k).trans (Matrix.mul_assoc ..).symm

lemma panel_reward_abs :
    |o.total (c.panel s A ha) - o.total (c.panel t A ha)| ≤
      Fintype.card X * (2 * fuel o.t s.portLayout t.portLayout (c.number * c.number)) := by
  have h := c.panel_reward o s t A ha
  have k := c.panel_reward o t s A ha
  unfold fuel at *
  rw [max_comm] at k
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

lemma retag_panel [Nonempty X] :
    |o.vol (c.panel s A ha) - o.vol (c.panel t A ha)| ≤
      2 * fuel o.t s.portLayout t.portLayout (c.number * c.number) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card X)
  conv_lhs => rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)), ← abs_mul, mul_sub]
  exact panel_reward_abs ..

end Clay

lemma Tablet.retag (p : Tablet X) (s t : p.clay.Ink) :
    |p.weight o s - p.weight o t| ≤
      ((Fintype.card (p.K ⊕ X) : ℝ) + Fintype.card p.K) *
        (2 * fuel o.t s.portLayout t.portLayout (p.clay.number * p.clay.number)) := by
  unfold weight Wheel.tally
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub ..).trans (add_le_add (p.clay.panel_reward_abs o s t _ p.surj)
    (p.clay.panel_reward_abs o s t _ (p.surj.rows Sum.inl_injective)))

lemma retag_dial {Y : Type} [Fintype Y] [Nonempty Y] (g : Gen X) (h : Gen Y)
    (M : Matrix Y X ℂ) (s t : PairTag g.portLayout h.portLayout) :
    |o.vol (dial g h M s) - o.vol (dial g h M t)| ≤
      4 * (2 * max s.portLayout.rad t.portLayout.rad + o.t) := by
  classical
  have n : (meld g h M).clay.number = 2 := by
    change ((Tablet.single g).sum (Tablet.single h)).clay.number = 2
    rw [Tray.sum_number]
    exact congrArg₂ Nat.add (Clay.once_number g) (Clay.once_number h)
  rw [← bare_meld, ← bare_meld]
  unfold Tablet.bare
  refine (Clay.retag_panel ..).trans ?_
  rw [n,fuel,Nat.cast_mul,Nat.cast_ofNat,Real.logb_mul (by norm_num) (by norm_num),
    Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  change 2 * ((2 * max s.portLayout.rad t.portLayout.rad + o.t) * (1+1)) ≤ _
  exact le_of_eq (by ring)

lemma retag_opening [Nonempty X] (g h : Gen X) (s t : PairTag g.portLayout h.portLayout) :
    |o.vol (opening g h s) - o.vol (opening g h t)| ≤
      4 * (2 * max s.portLayout.rad t.portLayout.rad + o.t) := by
  classical
  rw [← dial_one, ← dial_one]
  exact retag_dial ..

lemma fuel_nonneg (a b : PortLayout) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fuel t a b m :=
  mul_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (le_max_of_le_left a.rad_nonneg)) ht) (logb_nat_nonneg _)

lemma fuel_small {ι : Type} (b : ChargeScale ι) {m n : ι → PortLayout} {k : ι → ℕ}
    (hm : Cap b.U (fun i => (m i).rad / b.eps i))
    (hn : Cap b.U (fun i => (n i).rad / b.eps i))
    (hk : b.Polyn k) :
    Tendsto (fun i => fuel (b.t i) (m i) (n i) (k i)) b.U (𝓝 0) :=
  ((fuel_mild hm hn hk).tendsto (fun i =>
    div_nonneg (fuel_nonneg _ _ _ (b.t_pos i).le) (b.eps_pos i).le)).congr
      (fun i => mul_div_cancel₀ _ (b.eps_pos i).ne')

theorem Quotation.of_prerequisites [Hot] : Quotation where
  cost o _ _ _ _ _ h k _ _ _ _ A := h.cost o k _ A
  vol o _ _ _ _ _ _ _ _ s := s.vol o
  retag := Clay.retag
  panel _ _ _ _ _ _ _ _ _ := Clay.retag_panel ..
  weight := Tablet.retag
  opening := retag_opening
  fuel_small := TensorArrays.fuel_small
  hot := inferInstance
  arrow := Scroll.arrow_speckle
  gen_le := Speckle.on_briq

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
