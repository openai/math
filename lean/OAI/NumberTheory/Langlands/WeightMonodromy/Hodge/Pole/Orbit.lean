module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Contact
import OAI.ArithmeticGeometry.Langlands.Adic.DepthField
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog

/-!
# Orbit modulus for frame motion
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open Analysis.Langlands ArithmeticGeometry.Langlands

open FF Sen.CC Filter

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}

open Finset
open scoped MNA

local notation "Q" => ℚ_[p]
local notation "t₀" => t p (Cp p) b.I

public lemma pure_t (g : Gp p) :
    (pureTwist g).delta b.I = param g • t₀ := by
  rw [param, sub_smul, one_smul, ← smul_t]
  rfl

variable {d : Type} [Fintype d] [DecidableEq d]
  {F : Frame b d} {ρ : Gp p →* Matrix d d ℚ_[p]} (hm : Matching ρ F)
  (hc : Continuous ρ) (hi : ∀ g, ‖ρ g‖ ≤ 1)

local notation "ι" => (algebraMap Q b.R)

include hm in
public lemma galois_error (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, ∀ g, Deep p (param g) v →
      ‖(∑ k ∈ range m, param g ^ k • F.transport (pureTwist g) k) - (ρ g).map ι‖ ≤
      C * pRad p v ^ m := by
  obtain ⟨C,hC,r,hr,h⟩ := hm.galois m
  obtain ⟨a,ha⟩ := exists_pRad_eq p hr
  refine ⟨C * (‖F.Binv‖+1), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)]
    with v hv g hg
  let φ := (pureTwist g).map b.I
  have hφ : ‖φ.mapMatrix F.Binv‖ ≤ ‖F.Binv‖ :=
    MNA.norm_map_le _ (fun x => (B.norm_smul_galois g x).le)
  have eq : (ρ g).map ι * (g • F.B) * φ.mapMatrix F.Binv = (ρ g).map ι := by
    change _ * φ.mapMatrix F.B * _ = _
    rw [mul_assoc, ← map_mul, F.B_mul, map_one, mul_one]
  have et : (∑ k ∈ range m, param g ^ k • F.transport (pureTwist g) k) =
      (∑ k ∈ range m, param g ^ k • F.U k) * φ.mapMatrix F.Binv := by
    rw [sum_mul]
    exact sum_congr rfl fun k _ => (smul_mul_assoc ..).symm
  rw [et, ← eq, ← sub_mul, mul_right_comm]
  refine (norm_mul_le ..).trans (mul_le_mul ?_ (hφ.trans (le_add_of_nonneg_right zero_le_one))
    (norm_nonneg _) (mul_nonneg hC.le (pow_nonneg (pRad_nonneg ..) _)))
  rw [norm_sub_rev]
  refine (h g (ha ▸ (hg.mono hv))).trans ?_
  gcongr
  exact hg

include hc hi

lemma orbit_of_action {x : b.R} (a : ℝ)
    (h : ∀ᶠ m : ℕ in atTop, ∀ g, Deep p (param g) m → Deep p (ρ g - 1) m →
      Deep p (g • x - x) (a+m)) : OrbitModulus x := by
  intro n
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-a)),
    eventually_ge_atTop m₀,
    eventually_ge_atTop ((n+1)*(Fintype.card d * Fintype.card d + 1))]
    with v hv hv' hv''
  obtain ⟨M,hf,hd,hg⟩ := Adic.depth_field ρ hc hi ((n+1)*v)
  refine ⟨M,hf,hd.trans ?_,fun g hmem => (hm₀ _ (by rw [add_mul]; omega) g
    (hg g hmem).2 (hg g hmem).1).mono ?_⟩
  · rw [mul_right_comm, pow_two]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_right _ hv'')
  · push_cast
    linarith

public lemma contact_t [Adic.AxTransport] : Contact (fun ψ => ψ.map b.I t₀) := by
  obtain ⟨a,ha⟩ := exists_deep p t₀
  refine contact_map (orbit_of_action hc hi a (Eventually.of_forall fun m g hg _ => ?_))
  change Deep p ((pureTwist g).delta b.I) _
  rw [pure_t, add_comm, Deep, norm_smul, pRad_add]
  exact mul_le_mul hg ha (norm_nonneg _) (pRad_nonneg ..)

include hm

public lemma contact_Binv [Adic.AxTransport] (i j : d) :
    Contact (fun ψ => ψ.map b.I (F.Binv i j)) := by
  obtain ⟨a,ha⟩ := exists_deep p F.Binv
  obtain ⟨C,hC,h⟩ := galois_error hm 1
  obtain ⟨e,he⟩ := exists_pRad_eq p hC
  refine contact_map (orbit_of_action hc hi (a + min e 0) ?_)
  filter_upwards [h] with m hm' g hg hr
  have h₁ : Deep p (F.B * (g • F.Binv) - (ρ g).map ι) (e+m) := by
    specialize hm' g hg
    rw [sum_range_one, pow_zero, one_smul, Frame.transport, F.U_zero, pow_one] at hm'
    rw [Deep, pRad_add, he]
    exact hm'
  have h₂ : Deep p ((ρ g).map ι - 1) m := by
    have hh : Deep p ((ι).mapMatrix (ρ g - 1)) m :=
      (MNA.norm_map_le _ (f := ι) (fun x => by simp)).trans hr
    rw [map_sub, map_one] at hh
    exact hh
  have h₃ : Deep p (F.B * (g • F.Binv) - 1) (min e 0 + m) :=
    (h₁.mono (add_le_add_left (min_le_left ..) _)).trans
      (h₂.mono (add_le_of_nonpos_left (min_le_right ..)))
  have hh := ha.mul h₃
  rw [mul_sub, ← mul_assoc, F.Binv_mul, one_mul, mul_one, ← add_assoc] at hh
  exact (MNA.entry_le _ i j).trans hh

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
