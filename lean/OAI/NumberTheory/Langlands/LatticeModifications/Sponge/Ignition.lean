module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Cushion
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Deficit
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Ignition gives the rectangle bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {p : Lamps M} [Serre.Available.{0}]
variable {X Y Z : Batch M.N}

variable (U) in
lemma arm_rk (V : Arm p X)
    (ok : (plank U p).ok (glow p X)) :
    Tendsto (fun i => rk (V i)) U.f (𝓝 (rk ((plank U p).totalSub _ V))) := by
  rw [ULPlan.totalSub_eq _ _ ok, rk_monic (IsoA.inv_monic _)]
  exact (U.ranked_transfers _).sb ((plank U p).obj _ ok) V

variable (U) in
lemma arm_gap (V W : Arm p X)
    (ok : (plank U p).ok (glow p X)) :
    Tendsto (fun i => gap (V i) (W i)) U.f
      (𝓝 (gap ((plank U p).totalSub _ V) ((plank U p).totalSub _ W))) := by
  unfold gap
  rw [← ULPlan.totalSub_inf]
  exact (arm_rk U V ok).sub (arm_rk U (fun i => V i ⊓ W i) ok)

variable (U p) in
lemma meal_len (X : Batch M.N) (ok : (plank U p).ok (glow p X)) :
    Tendsto (fun i => len _ (glow p X i)) U.f (𝓝 (len _ (meal U p X))) := by
  simpa only [Sb.rk_top, ULPlan.totalSub_top] using!
    (arm_rk U (p := p) (X := X) (fun _ => ⊤) ok)

omit [Serre.Available] in
private lemma ignite_num {u g x s δ : ℝ}
    (hs : 0 < s)
    (h : ∀ ε : ℝ, 0 < ε →
      u * 1 ≤ g * s⁻¹ + (x * 1 - ((1-δ) * x - ε))) :
    s * u ≤ g + δ * x * s := by
  have : u ≤ g * s⁻¹ + δ * x :=
    le_of_forall_pos_le_add fun ε hε => by linarith only [h ε hε]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right this hs.le).trans_eq ?_
  rw [add_mul, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

variable {q : Pattern M X Y Z} {K : Sb (meal U p Z)} {s δ : ℝ}

theorem Ignites.cushion
    (h : ∀ᶠ i in U.f, (p i).Bright)
    (a : Lined U p q)
    (hs : 0 < s) (f : Ignites q K s δ) :
    Cushion q K s (δ * len _ (meal U p X) * s) := by
  obtain ⟨k, rfl, D, E, η, hD, hE, hf⟩ := f
  intro W
  refine ignite_num hs fun ε hε => le_of_tendsto_of_tendsto
    ((arm_rk U W a.fit).mul hD)
    (((arm_gap U _ k a.fitZ).mul hE).add
      (((meal_len U p X a.fit).mul hD).sub tendsto_const_nhds))
    ?_
  filter_upwards [h, hf ε hε] with i hi hb
  exact (load_gate_gap (q i) hi (η i) (k i) (W i)).trans
    (add_le_add le_rfl (sub_le_sub_left hb _))

/-- Reducing the size; the error also scales down. -/
lemma Cushion.reduce {t a : ℝ} (c : Cushion q K s (a * s))
    (ht : 0 ≤ t) (hst : t ≤ s) : Cushion q K t (a * t) := by
  intro V
  rcases le_total (rk ((plank U p).totalSub _ V)) a with hlo | hhi
  · rw [mul_comm a]
    exact le_add_of_nonneg_of_le (gap_nonneg _ _) (mul_le_mul_of_nonneg_left hlo ht)
  · have := mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr hhi)
    linarith only [this, c V]

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
