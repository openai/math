module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Public
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Response
public import OAI.NumberTheory.Langlands.EN.Physical
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Thermal pricing

Suppose we know a good thermal price (against a product probe) on the
digit side, and our target state is close to the compressed output.
Use RaySteam.Fee to pay this digit price plus background for the
corresponding probe test on the target. Patching row by row supplies the
short-duration cost bounds. We absorb errors including the fee tolerance
(using a norm bound on the target) and the square probe sizes.

This trades efficiency/complexity for methodological proximity: e.g.,
we don't patch all rows then transport probes at terminal duration (a
simpler direct pairing argument). We use a fee designed to be earned from
how the joint input starts moving from a product probe under the mixed
shear. See RaySteam.Public.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze

open Compression EN Real

variable {I : Type} [Fintype I]
  {M : I → Lab finiteKit}

abbrev probe (H : Geo finiteKit) (M : I → Lab finiteKit) (z : I → ℝ) :
    State H (.fpi M) :=
  tensPi (.fpi M) fun i => anchor H _ (z i)

def shortLabels (M : I → Lab finiteKit) (C : ℝ) : Prop :=
  ∀ i, log (Nat.card (M i)) ≤ C

variable {H : Geo finiteKit}

variable {C w T d η : ℝ} {z : I → ℝ}

lemma shortLabels.norm (h : shortLabels M C) (hr : HasRate H w)
    (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hc : Fintype.card I ≤ C) (hz : ∀ i, z i ∈ Set.Icc 0 T) :
    dist (probe H M z) 0 ^ 2 ≤ (C*T)^2 * w := by
  rw [probe, ← tensPi_zero (.fpi M), dist_tensPi]
  calc
    _ ≤ ∑ _i : I, T^2 * (w*C) := Finset.sum_le_sum fun i _ => by
      rw [dist_anchor_zero_sq]
      exact mul_le_mul (pow_le_pow_left₀ (hz i).1 (hz i).2 _)
        ((hr _).le.trans (mul_le_mul_of_nonneg_left (h i) hw))
        (rate_nonneg ..) (sq_nonneg _)
    _ ≤ C * (T^2 * (w*C)) := by
      simpa using mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- Allowed thermal error at probe horizon T, for a d-response.
Budget η is at the *full length* d. -/
def drift (C T d η : ℝ) : ℝ :=
  400001 * η * C * d + 2 * (C*T)^2 / d

/-- Error accounting. δ = fee's raw (sqrt energy) error;
depth perturbation y-v and δ are both budgeted at η*d√w. -/
private lemma response_budget {X : Type} [PseudoMetricSpace X] [Zero X] [CAT0 X]
    {y v p : X} {a b c δ : ℝ}
    (hd : 0 < d) (hw : 0 ≤ w) (hT : 0 ≤ T) (hTd : T ≤ d)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hηC : η ≤ C)
    (hδ : δ ≤ η*d*√w)
    (hp : dist p 0 ^ 2 ≤ (C*T)^2*w)
    (mix : dist y v ≤ η*d*√w)
    (hy : dist y 0 ≤ C*d*√w)
    (quote : |pairing v p - c - d*b*w| ≤
      100000 * δ * (dist v 0 + dist p 0 + δ))
    (nn : 0 ≤ δ)
    (hx : |c - d*a*w| ≤ (C*T)^2*w) :
    |response y d 0 p - w*(a+b)| ≤ w*drift C T d η := by
  have hp' : dist p 0 ≤ C*d*√w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hw]
    exact hp.trans (by gcongr)
  have sl : η*d*√w ≤ C*d*√w := by gcongr
  have hv : dist v 0 ≤ C*d*√w + C*d*√w := by
    refine (dist_triangle _ y _).trans (add_le_add ?_ hy)
    rw [dist_comm]
    exact mix.trans sl
  have move := (abs_pairing_sub_le y v p).trans
    (mul_le_mul mix hp' dist_nonneg (by positivity))
  have energy := add_le_add (add_le_add hv hp') (hδ.trans sl)
  have fee := quote.trans (mul_le_mul (mul_le_mul_of_nonneg_left hδ (by norm_num)) energy
    (by positivity) (by positivity))
  have eqn : response y d 0 p - w*(a+b) =
      (((pairing y p - pairing v p) + (pairing v p - c - d*b*w)) +
      (c - d*a*w) - dist p 0^2/2) / d := by
    rw [response, pairing, dist_comm p y, dist_comm 0]
    field_simp
    ring
  rw [eqn, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add move fee)) hx)) (?_ : _ ≤ (C*T)^2*w)).trans_eq ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact (half_le_self (sq_nonneg _)).trans hp
  · unfold drift
    field_simp
    linear_combination 400001 * η * C * d^2 * sq_sqrt hw

structure PatchSize (C S ε η : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : η ≤ C
  room : ∃ L, Accuracy patchK L ε ∧ S ≤ L ∧ C * L⁻¹ ≤ η^2

lemma compressed_response [PatchAPI] (good : Good H w)
    {ι : Type} [Fintype ι]
    {A : I → ALab finiteKit} {m : ∀ i, Msg ι Unit (M i)}
    {J : ∀ i, Mark ι Unit (A i)}
    {R S ε : ℝ} (size : PatchSize C S ε η)
    (patch : ∀ i, Patch (m i) (J i) R S ε)
    (ord : ∀ i, (m i).smooth = none)
    (short : shortLabels M C) (hc : Fintype.card I ≤ C)
    (hT : 0 ≤ T) (hd : 0 < d) (hz : ∀ i, z i ∈ Set.Icc 0 T)
    {x : State H (Lab.fpi (fun i => (A i).lab))} {y : State H (.fpi M)}
    (caps : Caps (ALab.fpi A) x 0 d)
    (mix : dist y (compress (Msg.pi m) (Mark.pi J) d x) ≤ η*d*√w)
    (fee : RaySteam.Fee) (emits : Emits (ALab.fpi A) x x)
    (digit : shortLabels (fun i => (A i).lab) C)
    (hTd : T ≤ d) (hy : dist y 0 ≤ C*d*√w)
    {a : ℝ}
    (price :
      let t := probe H (fun i => (A i).lab) z
      |pairing x t - d * a * w| ≤ dist t 0 ^ 2) :
    |response y d 0 (probe H M z) -
      w * (a + ∑ i, z i * backLen H w (m i) (J i).J)| ≤ w * drift C T d η := by
  obtain ⟨L,acc,hS,little⟩ := size.room
  have hw := good.pos.le
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 2).trans acc.two
  have hC := (Nat.cast_nonneg _).trans hc
  have hη := size.nonneg
  let B : I → ℝ := fun _ => L⁻¹ * w
  have row : ∀ t ∈ Set.Ioc (0:ℝ) d, ∀ i (z : State H (A i).lab), Caps (A i) z 0 t →
      cost (m i) (J i) t z ≤ t * B i :=
    fun _ _ i _ hz => (PatchAPI.laws.single acc hS (patch i) good hz).1.trans_eq (by unfold B; ring)
  have sumle : ∑ i, B i ≤ η^2 * w := by
    simp only [B, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc
      (by positivity)).trans little) hw
  have δ : √(d^2 * ∑ i, B i) ≤ η*d*√w := by
    rw [Real.sqrt_le_iff, mul_pow, sq_sqrt hw, mul_pow]
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left sumle (sq_nonneg _)).trans_eq (by ring)⟩
  refine response_budget hd hw hT hTd hC hη size.small δ (short.norm good.rate hw hC hc hz)
    mix hy ?_ (sqrt_nonneg _) (price.trans (digit.norm good.rate hw hC hc hz))
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [show ∀ a b, d*(a*b)*w = a*(b*d*w) from fun _ _ => by ring]
  exact fee good (fun i => (patch i).msg.valid) (fun i => (patch i).mark.mark) ord hd
    (fun i => show 0 ≤ B i by unfold B; positivity) ⟨d, hd, row⟩ caps emits z
    (fun i => ⟨(hz i).1, (hz i).2.trans hTd⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze
