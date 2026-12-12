module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SectorCost

/-!
# Extracting entropy along the exchange
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

/-- Input-to-output log price gain, after accounting for change of entropy
coefficient. -/
def Reward (w v p x y d : ℝ) : Prop :=
  0 < p → 0 < x ∧ 0 < y ∧ d ≤ Real.log y - Real.log x + (w-v) * Real.log p

lemma Reward.amplitude {w v p x y d t : ℝ} (h : Reward w v p x y d)
    (hw : 0 < w) (hv : 0 < v) (hp : 0 ≤ p) (ht : 0 < t) (M : ℝ) :
    ∃ c : ℂ, (‖c‖ ^ t * x) ^ w⁻¹ = p ∧
      p * (v + d - M) ≤
        (‖c‖ ^ t * y) ^ v⁻¹ * (v / Real.exp (M/v)) := by
  rcases hp.eq_or_lt with rfl|hp
  · exact ⟨0,by simp [Real.zero_rpow,hw.ne',hv.ne',ht.ne']⟩
  obtain ⟨hx,hy,hd⟩ := h hp
  let a := w * Real.log p - Real.log x
  refine ⟨Real.exp (a/t),?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, div_mul_cancel₀ _ ht.ne']
  constructor
  · rw [← Real.exp_log hx]
    dsimp [a]
    rw [← Real.exp_add,sub_add_cancel,←Real.exp_mul,mul_comm w,mul_inv_cancel_right₀ hw.ne',
      Real.exp_log hp]

  · calc
      _ = p * ((d-M)/v + 1) * v := by field_simp; ring
      _ ≤ p * Real.exp ((d-M)/v) * v := by gcongr; exact Real.add_one_le_exp _
      _ = Real.exp (Real.log p + (d-M)/v + M/v) * (v / Real.exp (M/v)) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log hp]
        field_simp
      _ ≤ _ := by
        rw [← Real.exp_log hy, ← Real.exp_add, ← Real.exp_mul]
        gcongr
        field_simp
        unfold a
        linarith

variable [Fintype X] [Fintype Y] [Nonempty (X ⊕ Y)]
variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : VolumeData)

open Tensor.Flat

lemma rewards {a : ℝ} (tg : g.Thread a) (r : Plane) {k p q : ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p+q = 1) {d e : ℝ} :
    let s := b.flip.hub k
    let w := width (lobby g.portLayout r) + b.t
    let u := width (hall g.portLayout r s) + b.t/2
    let pay := b.price.ρ (input g r)
    let get := b.price.ρ (output g r s)
    0 < w → 0 < u →
    Reward w u p (pay (vec (raw g))) (get (vec (signal g v))) d →
    Reward w u q (pay (vec (vac g v)))
      (get ((atten (X ⊕ Y) : ℂ) • vec (remote g 0))) e →
    p * d + q * e ≤ (price g a k + b.t) * Real.log 2 := by
  intro s w u pay get hw hu hx hy
  let M := (price g a k + b.t) * Real.log 2
  obtain ⟨α,hα,oα⟩ := hx.amplitude hw hu hp b.tpos M
  obtain ⟨β,hβ,oβ⟩ := hy.amplitude hw hu hq b.tpos M
  have low (z : ℂ) (hz : ‖z‖ = ‖α‖) :
      pay (z • vec (raw g) + β • vec (vac g v)) ≤ 1 := by

    apply (Real.rpow_le_rpow_iff (b.price.nonneg ..) zero_le_one (inv_pos.mpr hw)).mp
    refine (b.price.add _ (Finset.insert_nonempty ..) (input_supp ..) _ _).trans ?_
    rw [Thermal.smul,Thermal.smul,hz,hα,hβ,hone,Real.one_rpow]
  have out := Real.rpow_le_rpow (b.price.nonneg ..)
    (exchange g v b tg r hk α β low) (inv_nonneg.mpr hu.le)
  have E : 2 ^ price g a k * 2 ^ b.t = Real.exp M := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm]
  rw [split_price, ← smul_smul, Thermal.smul, Thermal.smul,
    E, ← Real.exp_mul, ← div_eq_mul_inv] at out
  have H := add_le_add oα oβ
  rw [← add_mul] at H
  have J := H.trans (mul_le_mul_of_nonneg_right out (by positivity))
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at J
  change _ ≤ M
  linarith only [J, show (p+q)*(u-M) = u-M by rw [hone,one_mul]]
