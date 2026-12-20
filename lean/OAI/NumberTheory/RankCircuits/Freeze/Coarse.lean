/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Beacon
public import OAI.NumberTheory.RankCircuits.Freeze.Cargo

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable {E : EC.Env} {δ θ : ℝˢ}

def coarseK (E : EC.Env) : ℝ := 100 * (1 + ballast E + E.r * (E.ℓ:ℝ)^2)

theorem coarseK_pos (E : EC.Env) : 0 < coarseK E := by
  unfold coarseK; positivity

@[scoped trop_trigger coarseK] theorem coarseK_standard (E : EC.Env) :
    0 < std (coarseK E) := by standardize; exact coarseK_pos E

private theorem coarseK_bounds (E : EC.Env) :
    2 * (rank E * primeBase E^2) ≤ std (coarseK E) ∧
      50 * (ballast E : ℝˢ) ≤ std (coarseK E) := by
  standardize; unfold coarseK; norm_num
  constructor <;> linarith only [show 0 ≤ E.r * (E.ℓ:ℝ)^2 by positivity,
    show 0 ≤ (ballast E : ℝ) by positivity]

@[trop_unfold] def Kindling (δ : ℝˢ) :=
  (Q 1600)⁻¹ ≤ δ ∧ δ ≼ 1

namespace Torch

variable (T : Torch z)

@[internal] def coarse (δ : ℝˢ) (k : Steps z) : Vibe z :=
  ★[j := job z.E, c := T.select δ, y := T.y](fun i =>
    Keys.mark j c (k i • y))

theorem coarse_apply (δ : ℝˢ) (k : Steps z) (i) :
    T.coarse δ k i = T.badgeAt (T.select δ) (k i) := by standardize; rfl

theorem kindling (h : Kindling δ) :
    T.High (T.select δ) ∧ T.heat (T.select δ) ≤ δ ∧
    δ < T.heat (T.select δ) * primeBase z.E ^ 2 :=
  T.select_limited (by trop) h.2

theorem coarse_safe (h : Kindling δ) {k : Steps z} (hk : ∀ i, Jet (k i)) :
    Safe (uniform (T.coarse δ k)) := by
  refine (signal_uniform (r := breeze) ?_).safe (by trop)
  intro i
  rw [coarse_apply]
  exact (T.badgeAt_watch (T.kindling h).1 _).mono ((T.kindling h).1.bill_le (hk i))

theorem coarse_signal (h : Kindling δ) {k : Steps z}
    (hk : ∀ i, |phase s.a (k i)| ≤ θ) :
    Signal (std (coarseK z.E) * θ^2 / δ * s.a) (uniform (T.coarse δ k)) := by
  refine signal_uniform (fun i => ?_)
  rw [coarse_apply]
  apply (T.badgeAt_watch (T.kindling h).1 _).mono
  rw [billAt_formula]
  specialize hk i
  rw [phase] at hk
  have l : 1 + 1 / S ≤ 2 := by linarith only [show 1 / S ≤ 1 by trop]
  have p : 0 < T.heat (T.select δ) := by trop [T.kindling h]
  let x := (k i : ℝˢ)/shearBase
  have s2 : hsqrt s.a ^ 2 = s.a := by
    have : 0 ≤ s.a := by trop
    standardize with this; exact Real.sq_sqrt this
  have ph : x ^ 2 ≤ θ^2 * s.a := by
    have f : (x / hsqrt s.a)^2 ≤ θ^2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hk 2)
    rwa [div_pow,s2,div_le_iff₀ (by trop)] at f
  have he : (T.heat (T.select δ))⁻¹ ≤ primeBase z.E ^ 2 / δ := by
    rw [← one_div, div_le_div_iff₀ p (by trop),one_mul,mul_comm]
    exact (T.kindling h).2.2.le
  rw [div_eq_mul_inv _ (T.heat _)]
  calc
    _ ≤ rank z.E * (θ^2 * s.a) * (primeBase z.E ^ 2 / δ) * 2 := by
      gcongr ?_ * ?_ * ?_ * ?_ <;> first | exact ph | trop
    _ = (2 * (rank z.E * primeBase z.E^2)) * θ^2 / δ * s.a := by ring
    _ ≤ _ := by gcongr <;> first | exact (coarseK_bounds z.E).1 | trop

theorem coarse_freight
    (hs : s.Mod gS) (h : Kindling δ) (ht : θ ≼ 1)
    {k : Steps z} (hk : ∀ i, |phase s.a (k i)| ≤ θ) :
    z.main.Freight s (T.cold s (uniform (T.coarse δ k))).hom
      (std (coarseK z.E) * θ^2 / δ * s.mu) := by
  apply ((T.coarse_signal h hk).freight_uniform T (by trop) (by trop)).relax
  apply AlmostLE.of_le
  rw [mul_assoc]
  gcongr ?_ * ?_
  · trop [coarseK_standard z.E]
  · rw [mul_comm]
    exact (le_div_iff₀ (by trop)).mp s.nu_bounds.2

end Torch

private theorem ballast_bdd (E : EC.Env) :
    0 ≤ (ballast E : ℝˢ) ∧ (ballast E : ℝˢ) ≼ 1 := by
  constructor
  · exact Nat.cast_nonneg _
  · rw [show (ballast E : ℝˢ) = std (ballast E : ℝ) by standardize; rfl]
    trop

private theorem spend (E : EC.Env) (h : Kindling δ) {q x : ℝˢ}
    (qn : 0 ≤ q) (qm : q ≼ 1 ∧ 1 ≼ q) (nn : 0 ≤ x) (heat : x ≤ δ) :
    2 * Camp.main.G.res (ballast E * (depthN E * chill + (20 * q) * x)) ≤
      Camp.main.G.res (std (coarseK E) * q * δ) := by
  have budget :
      depthN E * chill + (20 * q) * x ≤ 25 * q * δ := by
    have vl : (20 * q) * x ≤ (20 * q) * δ := mul_le_mul_of_nonneg_left heat (by positivity)
    linarith only [vl,show depthN E * chill ≤ 5 * q * δ by trop]
  have bb := ballast_bdd E
  have spend := (mul_le_mul_of_nonneg_left budget bb.1)
  have done :
      2 * (ballast E * (depthN E * chill + (20 * q) * x)) ≤
      std (coarseK E) * q * δ := by
    apply (mul_le_mul_of_nonneg_left spend (by norm_num : (0:ℝˢ)≤2)).trans
    calc
      _ = (50 * (ballast E : ℝˢ)) * q * δ := by ring
      _ ≤ _ := by gcongr <;> first | exact (coarseK_bounds E).2 | trop
  rtrop

variable [PlaceAPI]
variable {T : Torch z} {Y : Dome z.E → (wharf z s).Pt} {p : Dome z.E}

theorem Beacon.spray_coarse (b : Beacon T Y) (hs : z.main.Live s)
    (h : Kindling δ) (hp : NS p) {j} (hj : Jet j) :
    2 * (T.reef hs).spray (Y p) (T.badge j) (T.badgeAt (T.select δ) j) ≤
      Camp.main.G.res (std (coarseK z.E) * p.swap.charge * δ) := by
  have cp := charge_rate hp.pan_swap
  let n := T.select δ
  let K := 20 * p.swap.charge
  let c := K * T.baseHeat
  have cm : K ≼ 1 ∧ 0 ≤ K := by unfold K; trop
  have lev (r) : levelCharge c r = K * T.heat r := by
    unfold c levelCharge Torch.heat; rw [mul_assoc]
  have bp : 0 ≤ T.baseHeat := by trop [T.heat_eq]
  have hc : 0 ≤ c := mul_nonneg cm.2 bp
  have hi : T.High n := (T.kindling h).1
  have heat : T.heat n ≤ δ := (T.kindling h).2.1
  have nn (r) : 0 ≤ T.heat r := by unfold Torch.heat; positivity
  have dvd {r} (a : T.c ∣ r) (d : r ∣ n) : T.High r := by
    have e := hi.2
    exact ⟨a,by standardize with d e; exact dvd_trans d e⟩
  have pay (r) (a : T.c ∣ r) (d : r ∣ n) :
      (T.reef hs).Paid (Y p) r (Camp.main.G.res (chill + levelCharge c r)) := by
    rw [lev]
    apply b.paid hs hp r (dvd a d).2
    trop [nn n,nn r,T.heat_unfold r,T.heat_unfold n,
      (dvd a d).c_le,rung_le d hi.2]
  refine (mul_le_mul_of_nonneg_left ((T.reef hs).climb (Y p) (by clear * -; trop) hi.1 hi.2 hc
    (by clear * -; trop) (by rw [lev]; clear * - cm h heat nn; trop [nn n])
    (by clear * -; trop) pay (j • T.y)
    (fun r a d => (dvd a d).batten hj)) (by norm_num : (0:Camp.main.G.R) ≤ 2)).trans ?_
  rw [lev]
  exact spend z.E h (HPanel.charge_nonneg _) cp (nn n) heat

theorem Torch.spray_project (T : Torch z) (hs : z.main.Live s)
    (X : (z.main.X s).Flag) (u v : Wave z.E) :
    2 * (T.reef hs).spray ((wharf z s).project X X.fits_same) u v =
      (T.cold s (plain z u) • X).d₁ (T.cold s (plain z v) • X) / (z.main.X s).volumeUnit := by
  rw [←Reef.d₁_eq,T.reef_act,T.reef_act,Torch.dock,Torch.dock,Arena.Obj.act,Arena.Obj.act,
    Arena.Obj.move_project,Arena.Obj.move_project,Arena.Obj.d₁_project]
  exact Scale.res_val _

theorem Beacon.d₁_coarse (b : Beacon T Y) (hs : z.main.Live s)
    (h : Kindling δ) (hp : NS p) (X : (z.main.X s).Flag)
    (hX : Y p = (wharf z s).project X X.fits_same)
    {j} (hj : Jet j) :
    (T.cold s (uniform (T.flag (iconst _ j))) • X).d₁
        (T.cold s (uniform (T.coarse δ (iconst _ j))) • X) / (z.main.X s).volumeUnit ≤
      Camp.main.G.res (std (coarseK z.E) * p.swap.charge * δ) := by
  have f := b.spray_coarse hs h hp hj
  rw [hX,Torch.spray_project] at f
  rw [show uniform (T.flag (iconst _ j)) = plain z (T.badge j) by standardize; rfl]
  rw [show uniform (T.coarse δ (iconst _ j)) = plain z (T.badgeAt (T.select δ) j) by
    standardize; rfl]
  exact f

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
