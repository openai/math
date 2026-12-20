module
-- OAI.NumberTheory.EllipticRank: chill parameters, remove old application section.

public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Pen
public import OAI.NumberTheory.RankCircuits.Leaf.Chill
public import OAI.NumberTheory.RankCircuits.Ramp.Glacier

/-!
Entropy approximation for scalar Gaussian channels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous
open scoped Rack

variable {E : EC.Env} {B C : Obj.{0}}

namespace Chill
open Ramp
set_option synthInstance.maxSize 4096

open Radio
@[trop_unfold] def radius := Q 950
@[trop_unfold] def tol := (Q 951)⁻¹
@[trop_unfold] def colors := QN 953
@[internal] def mesh (σ : ℝˢ) := hnceil (σ / Q 952)

variable {n : ℕˢ}

@[trop_unfold] def Regime (n h : ℕˢ) (σ : ℝˢ) :=
  hlog n ≤ Q 600 ∧ expU 1023 ≤ σ ∧ expU 1023 * σ ≤ n ∧
  h ∣ n ∧ σ ≤ h ∧ (h:ℝˢ) ≤ U * σ

@[internal] def CodeOK (n h : ℕˢ) (σ : ℝˢ) :=
  ★[m := mesh σ, L := colors, R := radius, e := tol](Setup n h L m σ R e)

theorem codeOK {h σ} (c : Regime n h σ) : CodeOK n h σ := by
  have z : σ / Q 952 ≤ mesh σ ∧ (mesh σ : ℝˢ) ≤ σ / Q 952 + 1 := by
    have a : 0 ≤ σ / Q 952 := by trop
    standardize with a; exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one a).le⟩
  suffices 0 < σ ∧ (0:ℝˢ) < mesh σ ∧ (h:ℝˢ) ≤ colors * (mesh σ : ℝˢ) ∧
      0 < radius ∧ 2*radius < colors ∧ radius*σ + mesh σ < n / 2 ∧
      (2*radius + mesh σ/σ)*(mesh σ/σ) ≤ tol by
    unfold Regime at c
    standardize with c this
    obtain ⟨a,b,u,d,e,f,g⟩ := this
    exact ⟨a,c.2.2.2.2.1,c.2.2.2.1,by exact_mod_cast b,by exact_mod_cast u,d,e,f,g⟩
  unfold colors
  trop

@[internal] def leakage : ℝˢ := 4 * hlog ((colors:ℝˢ)*colors)

theorem leak_bound : leakage ≤ U := by
  unfold leakage colors
  rw [QN_cast]
  have : hlog (Q 953 * Q 953) = hlog (Q 953) + hlog (Q 953) := by
    have p := (Q_pos 953).ne'
    standardize with p; exact Real.log_mul p p
  trop

@[internal] def toll (n : ℕˢ) : ℝˢ :=
  let t := n * hexp (-(radius^2))
  ((n:ℝˢ)/hcard Coin + t) + (tol + t)

theorem toll_bound {h σ} (c : Regime n h σ) :
    songS.Tiny (toll n) := by
  have p : 0 < (n : ℝˢ) := by trop
  have : 0 ≤ hlog n := by
    have a : (1:ℝˢ) ≤ n := by trop
    standardize with a; exact Real.log_nonneg a
  have k : n * hexp (-(radius^2)) = (hexp (radius^2 - hlog n))⁻¹ := by
    standardize with p
    rw [Real.exp_sub,Real.exp_log p,Real.exp_neg,inv_div,div_eq_mul_inv]
  unfold toll
  rw [k]
  have z := coin_fee_tiny p (by trop)
  have r : 1 ≺ₐ[Q 920] hexp (radius^2 - hlog n) := by
    rw [← Q_exp]
    apply hexp_gap <;> trop [Q_exp 920,hlog_two]
  trop

@[internal] def prefixTag (h : ℕˢ) (x : Packet E ⟶ᵢ HZMod n) : Packet E ⟶ᵢ HZMod n :=
  ★(fun a => mark h (x a))
