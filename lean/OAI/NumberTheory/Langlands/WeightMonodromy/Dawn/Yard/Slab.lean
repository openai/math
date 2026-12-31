module

public import OAI.NumberTheory.Langlands.Yard
import OAI.NumberTheory.Langlands.Band.Pieces
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Entry prices at all precisions
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard

open Restr Restr.Packet Fold Beacon Real
variable {K P : GField} {r : Request K P} (y : Yard r)

abbrev deg := y.s.R.degree (y.s.tile y.W)

def quote0 (c ℓ u R : ℝ) :=
  y.W * (u*y.V) * ℓ + c * K.d * (u*y.V)^2 * (R + R^8)

def quote (c ℓ u z R : ℝ) := y.quote0 c ℓ u R * exp (z+ℓ)

def slip (R : ℝ) := (y.W + K.d * y.V) * exp (-R)

def floor (r : Request K P) (c : ℝ) :=
  max c (max (log (r.anchor : ℕ)) (log (NumberField.rootDiscr K)))

variable [OrbitLaw] {c R ℓ u : ℝ}

lemma quote_nonneg (hc : 1 ≤ c) (hR : floor r c ≤ R) (hv : Valid ℓ u) (z) :
    0 ≤ y.quote c ℓ u z R := by
  obtain ⟨hr,-⟩ := max_le_iff.mp hR
  have := hv.pos
  have := hv.u_pos
  have := y.pos
  have := y.vpos
  have : 0 < R := zero_lt_one.trans_le (hc.trans hr)
  unfold quote quote0
  positivity

omit [OrbitLaw] in
lemma quote_scale (hc : 1 ≤ c) (hR : floor r c ≤ R) (ℓ u z) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    y.quote c ℓ (a*u) z R ≤ a * y.quote c ℓ u z R := by
  obtain ⟨hr,-⟩ := max_le_iff.mp hR
  have : 0 < R := zero_lt_one.trans_le (hc.trans hr)
  have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.1 ha.2)
    (show 0 ≤ c*K.d*(u*y.V)^2*(R+R^8)*exp (z+ℓ) by positivity)
  unfold quote quote0
  linarith only [hh]

theorem entry (hp : y.s.Price c) (hc : 1 ≤ c) (hR : floor r c ≤ R)
    (hv : Valid ℓ u) (g z) :
    ∃ U, rdist (y.s.ink.mark y.W (y.cell g z (z+ℓ) u)) U ≤ y.slip R ∧
      -y.deg U ≤ ↑(y.quote c ℓ u z R) := by
  have hw := mul_pos hv.u_pos y.vpos
  have p := y.pos
  have := y.vpos
  rcases lt_or_ge (u*y.V * exp R) y.W with hl|hl
  · refine ⟨⊥,?_, by simpa using y.quote_nonneg hc hR hv z⟩
    simp [rdist,gap]
    rw [(y.fits hv g z).rk_mark y.law,y.slot_mass hv,y.coeff,slip,
      exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_right_comm]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [hv.short])).trans
      (hl.le.trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨hr,ha,hd⟩ := (show c ≤ R ∧ _ ∧ _ from
    ⟨(max_le_iff.mp hR).1,max_le_iff.mp (max_le_iff.mp hR).2⟩)
  have h : Ink.Params r.anchor c y.W (u*y.V) (Band.one g z (z+ℓ)) (z+ℓ) R R :=
    ⟨p.le,hw,(Band.one_le_Ico ..).trans (Band.Ico_mono (by linarith [hv.short]) le_rfl),
      hr,ha,hl, (add_one_le_exp _).trans' (by linarith),
      (Band.piecesLE_one _ _ _).mono (one_le_exp_iff.mpr (by linarith)),hd⟩
  obtain ⟨U,hU,hc⟩ := hp.proxy _ _ _ _ _ _ h
  refine ⟨U,?_,hc.trans (EReal.coe_le_coe ?_)⟩
  · rw [← Sb.dist_eq] at hU
    rw [rdist_comm]
    refine hU.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left y.vpos.le hv.u_le)
      (by positivity)).trans (le_add_of_nonneg_left p.le)
  have cost : (Band.one g z (z+ℓ)).cost ≤ ℓ * exp (z+ℓ) := by
    rw [Band.cost_one]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-ℓ)) (exp_pos (z+ℓ)).le
    rw [← exp_add,show -ℓ+(z+ℓ)=z by ring] at h
    exact max_le (by linarith) (mul_nonneg hv.pos.le (exp_pos _).le)
  unfold quote quote0
  linarith only [mul_le_mul_of_nonneg_left cost (mul_pos p hw).le]

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard
