module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite

/-!
# Whittaker evaluation on adelic forms
-/

@[expose] public section
noncomputable section

open Matrix UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.Modularity

open MixedTate.Modular

namespace GLQr

protected def n (x : ℚ) : GLQr :=
  ⟨G2.n ℚ x, show 0 < (G2.n ℚ x).det.val by simp⟩

protected def a (r : ℚˣ) (h : 0 < r.val) : GLQr :=
  ⟨G2.a ℚ r, show 0 < (G2.a ℚ r).det.val by rwa [G2.det_a]⟩

protected def d (r : ℚˣ) (h : 0 < r.val) : GLQr :=
  ⟨G2.d ℚ r, show 0 < (G2.d ℚ r).det.val by rwa [G2.det_d]⟩

protected def z (r : ℚˣ) : GLQr :=
  ⟨G2.z ℚ r, show 0 < (G2.z ℚ r).det.val by simpa using sq_pos_of_ne_zero r.ne_zero⟩

theorem coe_n (x) : (GLQr.n x).val = G2.n ℚ x := rfl

theorem ad_n (x) : ad (GLQr.n x) = GLAd.n (Af.rat x) :=
  by rw [ad_eq, coe_n, GLAd.rat_n]

theorem coe_a (r h) : (GLQr.a r h).val = G2.a ℚ r := rfl

theorem ad_a (r h) : ad (GLQr.a r h) = GLAd.a (Ifd.rat r) :=
  by rw [ad_eq, coe_a, GLAd.rat_a]

theorem coe_d (r h) : (GLQr.d r h).val = G2.d ℚ r := rfl

theorem ad_d (r h) : ad (GLQr.d r h) = GLAd.d (Ifd.rat r) :=
  by rw [ad_eq, coe_d, GLAd.rat_d]

theorem coe_z (r) : (GLQr.z r).val = G2.z ℚ r := rfl

theorem ad_z (r) : ad (GLQr.z r) = GLAd.z (Ifd.rat r) :=
  by rw [ad_eq, coe_z, GLAd.rat_z]

theorem adj_n (x) : adj (GLQr.n x).val = Bmat 1 (-x) 1 := by
  apply Units.ext
  simp [val_adj, coe_n, adjugate_fin_two, val_B (by simp : (0:ℚ)<1*1)]

theorem adj_a (r h) : adj (GLQr.a r h).val = Bmat 1 0 r.val := by
  apply Units.ext
  simp [val_adj, coe_a, adjugate_fin_two, val_B (mul_pos one_pos h)]

theorem adj_d (r h) : adj (GLQr.d r h).val = Bmat r.val 0 1 := by
  apply Units.ext
  simp [val_adj, coe_d, adjugate_fin_two, val_B (mul_pos h one_pos)]

theorem adj_z (r) : adj (GLQr.z r).val = Zmat r.val := by
  apply Units.ext
  simp [val_adj, coe_z, adjugate_fin_two, val_Z r.ne_zero]

end GLQr

namespace A
open GLAd

variable {k : ℕ}

theorem regular (v : rep k) (g : GLAd) : Regular (v.val g) :=
  regular_global ((form v).isGlobal g)

theorem center (v : rep k) (r : ℚˣ) :
    (rep k).ρ (z (Ifd.rat r)) v = (r.val:ℂ)^((k:ℤ)-2) • v := by
  refine Subtype.ext (funext fun g => ?_)
  rw [val_ρ, ← z_comm]
  rw [← GLQr.ad_z, (form v).slash, GLQr.adj_z, slash_Z r.ne_zero]
  rfl

theorem W_n_rat (v : rep k) (g : GLAd) (x : ℚ) :
    W k ((rep k).ρ (n (Af.rat x) * g) v) =
      Complex.exp (-2 * Real.pi * Complex.I * x) * W k ((rep k).ρ g v) := by
  let φ (τ : ℍ) := toReal (Bmat 1 (-x) 1) • τ
  have e : v.val (n (Af.rat x) * g) = v.val g ∘ φ := by
    rw [← GLQr.ad_n, (form v).slash, GLQr.adj_n]
    funext τ
    rw [slash_B (by simp)]
    simp [φ]
  rw [W_ρ, W_ρ, e, (regular v g).Q_affine 1 one_pos (-x) φ]
  · simp [mul_comm]
  · intro τ
    dsimp only [φ]
    rw [smul_B (by simp)]
    simp

theorem W_n (v : rep k) (ψ : Af → ℂ) (hc : Continuous ψ)
    (hrat : ∀ x : ℚ, ψ (Af.rat x) = Complex.exp (-2 * Real.pi * Complex.I * x)) (x : Af) :
    W k ((rep k).ρ (n x) v) = ψ x * W k v := by
  refine Af.dense_rat.induction_on x (isClosed_eq ?_ (hc.mul continuous_const)) (fun y => ?_)
  · exact (((form v).smooth.comp (Q 1)).continuous.comp continuous_n).congr
      (fun y => (W_ρ v (n y)).symm)
  · simpa [hrat] using W_n_rat v 1 y

theorem Q_unit (v : rep k) (g : GLAd) (r : ℚˣ) (hr : 0 < r.val) :
    Q r.val (v.val g) = r.val * W k ((rep k).ρ (a (Ifd.rat r) * g) v) := by
  let φ (τ : ℍ) := toReal (Bmat 1 0 r.val) • τ
  have e : v.val (a (Ifd.rat r) * g) = (r.val:ℂ)⁻¹ • (v.val g ∘ φ) := by
    rw [← GLQr.ad_a _ hr, (form v).slash, GLQr.adj_a]
    funext τ
    rw [slash_B (mul_pos one_pos hr)]
    simp [φ,div_eq_inv_mul]
  rw [W_ρ,e,map_smul,smul_eq_mul,mul_inv_cancel_left₀ (by exact_mod_cast hr.ne'),
    (regular v g).Q_affine r.val⁻¹ (inv_pos.mpr hr) 0 φ]
  · simp
  · intro τ; dsimp only [φ]
    rw [smul_B (mul_pos one_pos hr)]
    simp [div_eq_inv_mul]

theorem Q_eq (v : rep k) (g : GLAd) (r : ℚ) (hr : 0 < r) :
    Q r (v.val g) =
      r * W k ((rep k).ρ (a (Ifd.rat (Units.mk0 r hr.ne')) * g) v) :=
  Q_unit v g (Units.mk0 r hr.ne') hr

theorem W_detect (v : rep k) (h : ∀ g, W k ((rep k).ρ g v) = 0) : v = 0 := by
  refine Subtype.ext (funext fun g => (regular v g).ext Regular.zero (fun r => ?_))
  change Q r (v.val g) = Q r 0
  rw [map_zero]
  obtain hr|rfl|hr := lt_trichotomy r 0
  · exact (regular v g).Q_neg hr
  · exact Q_zero_global ((form v).isGlobal g)
  · rw [Q_eq v g r hr, h, mul_zero]

end A
end OAI.NumberTheory.Transcendence.Modularity
