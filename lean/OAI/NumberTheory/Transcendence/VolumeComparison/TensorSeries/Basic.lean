module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Amplification
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.PowerBound
public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Depth

/-!
# Waves

Hypotheses supporting a version of row price comparison (*p-adic Schanuel* §8; *Arithmetic estimates*
§H9 and §13).

Significant debts also to our earlier proofs by row price (notably
power limit method from IteratedPeriods p-adic Schanuel).

* We want a cold target for a series tensor.
* Series coefficients are in the ambient field F of the price
  bridge; but we have growth control pulled from number field K.
* The tame expense C bounds stretch, also the cost of a lower anchor
  on fees.
* Cold peaks here; values maximum, bounded above.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}

structure TensorSeries (M : PortLayout) (X : Type) [Fintype X] [Nonempty X]
    (i : K →+* F) (d : Level) (S : J → ℝ) (s : GrowthBudget K e) (C : ℝ) where
  board : Matrix X M.port (Puiseux J F)
  R_le : d.R ≤ C
  dep : ∀ j, 0 < S j
  card : Fintype.card X ≤ Fintype.card M.port
  gap : d.R * (breadth M.port - breadth X) ≤ C
  stretch : swell M d.R * breadth M.port - d.R * breadth X ≤ C
  dim : d.lam^2 * breadth M.port ≤ C * d.R / d.k^2
  pit : d.lam * s.pit S ≤ C
  high (v) (σ : F →+* completedAt v) :
    Quote e v σ (s.h v (σ.comp i)) s.m (s.b v (σ.comp i)) board
  live (σ : F →+* ℂ) (W : J → ℝ) (hw : ∀ j, s.h none (σ.comp i) j < W j)
    (θ : J → Circle) :
    vec ((Port.tinted σ e W θ).evalM board) ≠ 0
  low (A : ℝ) (ha : 0 < A) (σ : F →+* ℂ) (hg : s.Good S A none (σ.comp i))
    (θ : J → Circle) (P : Thermal (A*d.lam)) (h : ℝ) :
    -C ≤ water .arch P M ((Port.tinted σ e (matched S A) θ).evalM board) h

namespace TensorSeries

variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

include T in
theorem pos : 0 < C := d.R_pos.trans_le T.R_le

def power (l : ℕ) : Matrix (Fin l → X) (amp (Fin l) M).port (Puiseux J F) :=
  piKronecker fun _ => T.board

def crest (l : ℕ) : (J → ℤ) → Matrix (Fin l → X) (amp (Fin l) M).port F :=
  coeffM (T.power l)

abbrev scene (M : PortLayout) (X : Type) (l : ℕ) (h : ℝ) :=
  berth (amp (Fin l) M) (Fin l → X) h

theorem power_high (l : ℕ) (v) (σ : F →+* completedAt v) :
    Quote e v σ (s.h v (σ.comp i)) (l • s.m) (l * s.b v (σ.comp i)) (T.power l) := by
  simpa only [Fintype.card_fin] using!
    (quote_pi fun _ : Fin l => T.high v σ)

theorem power_eval {f : ValuationType} [CompleteSpace f.Top] (l : ℕ) (p : Port J F f)
    (ha : AbsoluteM p.σ p.z T.board) :
    p.evalM (T.power l) = piKronecker fun _ => p.evalM T.board :=
  Port.evalM_pi _ fun _ => ha

theorem water_power {f : ValuationType} [CompleteSpace f.Top] {t : ℝ} (P : f.Price t) (l : ℕ)
    (p : Port J F f) (ha : AbsoluteM p.σ p.z T.board)
    (hn : vec (p.evalM T.board) ≠ 0) (h : ℝ) :
    water f P (amp (Fin l) M) (p.evalM (T.power l)) h =
      l * water f P M (p.evalM T.board) h := by
  rw [T.power_eval l p ha, water_amp _ _ _ _ _ (fun _ => hn)]
  simp

theorem power_live {f : ValuationType} [CompleteSpace f.Top] (l : ℕ) (p : Port J F f)
    (ha : AbsoluteM p.σ p.z T.board) (hn : vec (p.evalM T.board) ≠ 0) :
    vec (p.evalM (T.power l)) ≠ 0 := by
  rw [T.power_eval l p ha]
  exact amp_vec_ne fun _ => hn

theorem abs_air {σ : F →+* ℂ} {W : J → ℝ} (hw : ∀ j, s.h none (σ.comp i) j < W j)
    (θ : J → Circle) : AbsoluteM σ (tint e W θ) T.board :=
  (T.high none σ).bulk.guard.absolute (T.high none σ).pole
    ⟨fun _ => (norm_tint ..).le, fun _ _ => norm_tint ..⟩ hw

variable (B : ConicProfile F)

include B in
theorem crest_ne (l : ℕ) : ∃ a, vec (T.crest l a) ≠ 0 := by
  let W (j) := s.h none (B.incl.comp i) j + 1
  have hw (j) : s.h none (B.incl.comp i) j < W j := lt_add_one _
  by_contra! hz
  have hp : T.power l = 0 := by
    ext x y a
    exact congrFun (hz a) (x,y)
  apply T.power_live l (.tinted B.incl e W 1) (T.abs_air hw 1) (T.live _ _ hw _)
  rw [hp]
  funext p
  simp [vec, Port.evalM_apply]

/-- Cold value at a coefficient, per copy. -/
def value (h : ℝ) (l : ℕ) (a : J → ℤ) : ℝ :=
  (B.log (scene M X l h) (vec (T.crest l a)) - h * breadth (Fin l → X)
    - d.lam * depth e S a) / l

def values (h : ℝ) (l : ℕ) : Set ℝ :=
  T.value B h l '' {a | vec (T.crest l a) ≠ 0}

def peak (h : ℝ) (l : ℕ) : ℝ := sSup (T.values B h l)

def tide (h : ℝ) : ℝ := limsup (T.peak B h) atTop

def target : ℝ := limsup (T.tide B) atTop

variable {h j : ℝ} {l : ℕ} {a : J → ℤ}

include B in
theorem crest_pole (ha : vec (T.crest l a) ≠ 0) : 0 ≤ a + l • s.m :=
  (T.power_high l none B.incl).pole a (fun z => ha (congrArg vec z))

theorem value_mul (hl : 0 < l) (h a) :
    T.value B h l a * l =
      B.log (scene M X l h) (vec (T.crest l a)) - h * breadth (Fin l → X)
        - d.lam * depth e S a :=
  div_mul_cancel₀ _ (by positivity)

theorem value_anti (ha : vec (T.crest l a) ≠ 0) (hj : h ≤ j) :
    T.value B j l a ≤ T.value B h l a :=
  div_le_div_of_nonneg_right
    (sub_le_sub (berth_cold_anti (amp (Fin l) M) B _ ha hj) le_rfl) (by positivity)

theorem value_upper (hh : d.R ≤ h) (hl : 0 < l) (ha : vec (T.crest l a) ≠ 0) :
    T.value B h l a * l ≤
      2*C*l - d.lam * depth e S (a + l • s.m) := by
  refine (mul_le_mul_of_nonneg_right (T.value_anti B ha hh) (by positivity)).trans ?_
  rw [T.value_mul B hl]
  refine (sub_le_sub (sub_le_sub ((stretch_cold _ B _ ha d.R_pos).trans
    (mul_le_mul_of_nonneg_right (swell_amp _ _ d.R_pos) (breadth_nonneg _))) le_rfl) le_rfl).trans ?_
  rw [breadth_amp, breadth_pi, Fintype.card_fin, depth_add_right, depth_nsmul]
  have ip : d.lam * depth e S s.m ≤ C := T.pit
  linear_combination (l:ℝ) * ip + (l:ℝ) * T.stretch

theorem maximum (hh : d.R ≤ h) (hl : 0 < l) :
    IsGreatest (T.values B h l) (T.peak B h l) := by
  let A := {a | vec (T.crest l a) ≠ 0}
  let V := T.value B h l
  obtain ⟨x,hx⟩ := T.crest_ne B l
  have hs : Summable (A.indicator fun a => Real.exp (V a * l)) := by
    refine summable_of_sum_le (fun a => Set.indicator_nonneg (by intros; positivity) _) fun t =>
      sum_le_geo e (h := d.lam • S) (fun j => mul_pos d.lam_pos (T.dep j))
        (l • s.m) t (c := 2*C*l) (fun a ha => ?_)
    have mem : a ∈ A := by_contra fun h => ha.ne' (Set.indicator_of_notMem h _)
    rw [Set.indicator_of_mem mem, depth_smul]
    exact ⟨T.crest_pole B mem, Real.exp_le_exp.mpr (T.value_upper B hh hl mem)⟩
  obtain ⟨a,ha,hv⟩ := continuous_of_discreteTopology.continuousOn.exists_isMaxOn'
    (f := V) (isClosed_discrete A) (show x ∈ A from hx) (by
      rw [cocompact_eq_cofinite, eventually_inf_principal]
      filter_upwards [hs.tendsto_cofinite_zero.eventually_le_const
        (Real.exp_pos (V x * l))] with a hsm ha
      rw [Set.indicator_of_mem ha, Real.exp_le_exp] at hsm
      exact le_of_mul_le_mul_right hsm (by positivity))
  have H : IsGreatest (T.values B h l) (V a) :=
    ⟨⟨a,ha,rfl⟩, by rintro _ ⟨y,hy,rfl⟩; exact hv hy⟩
  rwa [peak, H.csSup_eq]

theorem peak_ge (hh : d.R ≤ h) (hl : 0 < l) (ha : vec (T.crest l a) ≠ 0) :
    T.value B h l a ≤ T.peak B h l :=
  (T.maximum B hh hl).2 ⟨a, ha, rfl⟩

theorem peak_anti (hh : d.R ≤ h) (hl : 0 < l) (hj : h ≤ j) :
    T.peak B j l ≤ T.peak B h l := by
  obtain ⟨a,ha,hv⟩ := (T.maximum B (hh.trans hj) hl).1
  exact hv.ge.trans ((T.value_anti B ha hj).trans (T.peak_ge B hh hl ha))

theorem peak_le (hh : d.R ≤ h) (hl : 0 < l) :
    T.peak B h l ≤ 2*C := by
  obtain ⟨a,ha,hv⟩ := (T.maximum B hh hl).1
  rw [← hv]
  exact le_of_mul_le_mul_right
    ((T.value_upper B hh hl ha).trans (sub_le_self _ (mul_nonneg d.lam_pos.le
      (depth_nonneg e (fun j => (T.dep j).le) (T.crest_pole B ha))))) (by positivity)

end TensorSeries
end OAI.NumberTheory.Transcendence.VolumeComparison
