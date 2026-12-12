module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.ComplexPlace
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Series
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Evaluation

/-!
# Upper interpolation at disks and tori

Insert thermal upper bound, estimate by peak plus a multiple of
cold control for radial slack; then geometric cost at power-independent
soft width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

variable (B : ConicProfile F) {h : ℝ}
variable {v : RPlace} {f : ValuationType} (o : Dock v f) (σ : F →+* completedAt v)
variable {A t u q : ℝ} {W : J → ℝ}

omit [Fintype J] in
theorem matched_mul (ha : 0 < A) (V : J → ℝ) :
    A • matched V A = V :=
  funext fun _ => mul_div_cancel₀ _ ha.ne'

theorem margin_penalty (ha : 0 < A) {H : J → ℝ}
    (mar : Margin S A W H u) (m a : J → ℤ) (hp : 0 ≤ a + m)
    (ht : t = A*d.lam) :
    d.lam * depth e S a + t * depth e H (a+m) - t * depth e W a ≤
      t * depth e (W - matched S A) m + u * d.lam * depth e S (a+m) := by
  have h := depth_mono_left e
    (show (1-u) • matched S A ≤ W - H from mar.bound) hp
  have mS (x) : depth e S x = A * depth e (matched S A) x := by
    rw [← depth_smul, matched_mul ha]
  rw [depth_sub_left, depth_smul, depth_add_right, depth_add_right] at h
  rw [ht, depth_sub_left, depth_add_right e S, mS, mS m]
  have := d.lam_pos
  linear_combination A * d.lam * h

include o in
theorem buffer (hh : d.R ≤ h) (ha : 0 < A) (ht : t = A*d.lam)
    (mar : Margin S A W (s.h v (σ.comp i)) u)
    (hu : u < q) (hq : q < 1)
    {l : ℕ} (hl : 0 < l) {a} (hn : vec (T.crest l a) ≠ 0) :
    B.log (scene M X l h) (vec (T.crest l a)) + t * T.cap l a v σ - t * depth e W a ≤
      (h + splash f t) * breadth (Fin l → X) +
        ((1-q)*T.peak B h l + q*(2*C) + t*(s.b v (σ.comp i) + s.pit (W - matched S A))) * l -
        depth e (((q-u)*d.lam) • S) (a + l • s.m) := by
  rw [cap, o.half, depth_smul, GrowthBudget.pit]
  have qu := mar.nonneg.trans hu.le
  have oq := sub_nonneg.mpr hq.le
  have m := margin_penalty (e := e) ha mar (l • s.m) a (T.crest_pole B hn) ht
  rw [depth_nsmul] at m
  linear_combination
    q * T.value_upper B hh hl hn + (1-q) * (l:ℝ) * T.peak_ge B hh hl hn -
      T.value_mul B hl h a + m

private theorem cost_factor (P : Warm v t)
    {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y) (y : Y → completedAt v) (z : f.Top)
    (ne : f.down ∘ (fun j => o.ι (y j) * z) ≠ 0) (D : ℝ) (hz : ‖z‖ ≤ Real.exp (-D)) :
    y ≠ 0 ∧
    Real.log (f.cost (o.price P) L (f.down ∘ (fun j => o.ι (y j) * z))) ≤
      P.log L y - t * D := by
  have eq : f.down ∘ (fun j => o.ι (y j) * z) =
      f.down z • (f.down ∘ o.ι ∘ y) := by ext; simp [mul_comm]
  rw [eq] at ne ⊢
  have hn : f.down ∘ o.ι ∘ y ≠ 0 := by intro h; rw [h,smul_zero] at ne; contradiction
  have zn : z ≠ 0 := by rintro rfl; simp at ne
  have zp := norm_pos_iff.mpr zn
  refine ⟨by rintro rfl; simp at hn, ?_⟩
  rw [cost_smul, f.v_down, Real.log_mul (Real.rpow_pos_of_pos zp _).ne'
    (cost_pos _ _ _ hn).ne', Real.log_rpow zp, o.log]
  have ht := cost_tpos f (o.price P)
  linear_combination t * (Real.log_le_iff_le_exp zp).mpr hz

abbrev pulse (P : Warm v t) (z : J → f.Top) (h : ℝ) : ℝ :=
  water f (o.price P) M ((o.port σ z).evalM T.board) h

theorem abs_board {z : J → f.Top} (hz : Inside e s.m W z)
    (hw : ∀ j, s.h v (σ.comp i) j < W j) :
    AbsoluteM (o.ι.comp σ) z T.board :=
  (T.high v σ).bulk.guard.absolute_ext (T.high v σ).pole hz hw fun _ => o.norm _

theorem abs_power (l : ℕ) {z : J → f.Top} (hz : Inside e s.m W z)
    (hw : ∀ j, s.h v (σ.comp i) j < W j) :
    AbsoluteM (o.ι.comp σ) z (T.power l) :=
  (T.power_high l v σ).bulk.guard.absolute_ext (T.power_high l v σ).pole
    ⟨hz.le_rad, fun j hj => hz.eq_rad j (by
      by_contra! neg
      exact hj.not_ge (nsmul_nonpos neg l))⟩ hw fun _ => o.norm _

theorem buffered [CompleteSpace f.Top]
    (hh : d.R ≤ h) (ha : 0 < A) (ht : t = A*d.lam)
    (mar : Margin S A W (s.h v (σ.comp i)) u)
    (hu : u < q) (hq : q < 1)
    {z : J → f.Top} (hz : Inside e s.m W z)
    (hn : vec ((o.port σ z).evalM T.board) ≠ 0)
    {P : Warm v t} (good : PriceBounds B v σ P) :
    ∃ D : ℝ, ∀ l : ℕ, 0 < l → T.pulse o σ P z h ≤
      (1-q)*T.peak B h l + q*(2*C) + t*(s.b v (σ.comp i) + s.pit (W - matched S A)) + D / l := by
  let H := ((q-u)*d.lam) • S
  have hH j : 0 < H j := mul_pos (mul_pos (sub_pos.mpr hu) d.lam_pos) (T.dep j)
  let r := Flat.width (docks M h) + t
  refine ⟨r * geo e (r⁻¹ • H), fun l hl => ?_⟩
  have hw := mar.safe T.dep ha
  have hab := T.abs_board o σ hz hw
  have hl' : (0:ℝ) < l := by positivity
  rw [← mul_le_mul_iff_left₀ hl', add_mul, div_mul_cancel₀ _ hl'.ne',
    pulse, mul_comm _ (l:ℝ), ← T.water_power _ l _ hab hn, water_eq,
    sub_le_iff_le_add', ← add_assoc]
  let g (a : J → ℤ) x := o.ι (σ (vec (T.crest l a) x)) * mon z a
  have hg : HasSum g (vec (evalM (o.ι.comp σ) z (T.power l))) :=
    Pi.hasSum.mpr fun x => (T.abs_power o σ l hz hw x.1 x.2).hasSum
  refine cost_mesh _ _ _ e (l • s.m) H hH hg (T.power_live l _ hab hn) _
    (fun a he => ?_) (docks_nonempty M h) (docks_amp ..) rfl
  have ne : vec (T.crest l a) ≠ 0 := by
    intro eq; apply he; ext; simp [g,eq]
  have hp := T.crest_pole B ne
  have hz' : ‖mon z a‖ ≤ Real.exp (-depth e W a) :=
    norm_mon_le e hz.le_rad fun j hj => hz.eq_rad j (by
      by_contra! neg
      exact (hp j).not_gt (add_neg_of_neg_of_nonpos hj (nsmul_nonpos neg _)))
  refine ⟨hp, ?_⟩
  exact (cost_factor o P _ (σ ∘ vec (T.crest l a)) _ he _ hz').2.trans
    ((sub_le_sub (T.cap_upper B ne (ht.symm ▸ (mul_pos ha d.lam_pos).le) good h)
      le_rfl).trans (T.buffer B o σ hh ha ht mar hu hq hl ne))

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
