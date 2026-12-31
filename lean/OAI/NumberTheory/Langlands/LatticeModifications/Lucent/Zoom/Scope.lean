module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.See
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Align
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Smooth

/-!
Tangent tests meet the alignment criterion; fixed and moving spots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

universe u
open Filter Set Crystal MeasureTheory
open scoped ENNReal

variable {T : Type} {W : UFrame T}
  {I : Type u} {U : UFrame I} {a : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i} (Z : Zoom W)

variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {z : ι → ℝ} {b : ℝ}
  {y : T → ι → ℝ} {H R : T → ℝ}
  {D : (ι → ℝ) → ℝ → a.Pic X}

namespace Zoom

/-- Relative rank derivative. -/
def Linear (D : (ι → ℝ) → ℝ → a.Pic X) (y : T → ι → ℝ) (H : T → ℝ)
    (L : Directional ι) :=
  ∀ (u : ι → ℝ) (h : ℝ), Tendsto (fun i =>
    (gap (D (y i + Z.ε i • u) (H i + Z.ε i * h)) ⊥ - gap (D (y i) (H i)) ⊥) /
      Z.ε i) W.f (𝓝 (L (u,h)))

lemma linear_fixed (thin : Tendsto Z.ε W.f (𝓝 0)) (p : Center K D z b) :
    ∃ L, Z.Linear D (fun _ => z) (fun _ => b) L ∧
      HasDerivAt (fun t => gap (D z t) ⊥) (L (0,1)) b := by
  obtain ⟨d,h⟩ := p.smooth
  exact ⟨d.toLinearMap, fun u k =>
    velocity_at h thin (Eventually.of_forall Z.pos) (u,k), fee_deriv h⟩

variable {Z} (k : GoodCone K) (p : Aim Z K z b y H R)
include k p

lemma linear_clear {c} (g : Clear K D c) :
    ∃ L, Z.Linear D y H L ∧ L (0,1) = c * simplexVol z b := by
  obtain ⟨d,hd⟩ := call_strict p.depth p.height
  have e := (fee_deriv hd.hasFDerivAt).unique (call_deriv z p.height)
  refine ⟨c • d.toLinearMap, ?_, by rw [← e]; rfl⟩
  intro u h
  have t := velocity_strict hd (p.point.prodMk_nhds p.fee) p.thin
    (Eventually.of_forall fun i => mul_pos (p.scale i) (Z.pos i)) (u,h)
  refine (t.const_mul c).congr' ?_
  filter_upwards [p.mem k u, p.center] with i hi hi'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_smul, ← smul_add, mul_assoc, ← mul_add, call_radial _ _ (p.scale i),
    call_radial _ _ (p.scale i), g _ hi, g _ hi',
    ← mul_sub, mul_div_mul_left _ _ (p.scale i).ne', ← mul_sub, mul_div_assoc]

variable (q : Outline K D)
  {u v : ι → ℝ} {h t : ℝ}

include q

lemma compare (g : Behind z b u h v t) :
    ∀ᶠ i in W.f, D (y i + Z.ε i • u) (H i + Z.ε i*h) ≤
      D (y i + Z.ε i • v) (H i + Z.ε i*t) := by
  have e : ∀ᶠ i in W.f, ∀ j,
      (H i + Z.ε i*h) * (v j - u j) < (t-h) * (y i + Z.ε i • u) j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [((p.fee_add h).mul_const (v j-u j)).eventually_lt
      ((tendsto_pi_nhds.mp (p.point_add u) j).const_mul (t-h)) (g.2 j)] with i hi
    rw [mul_assoc, Pi.smul_apply, smul_eq_mul, mul_left_comm (t-h)] at hi
    exact lt_of_mul_lt_mul_left hi (p.scale i).le
  filter_upwards [p.mem k u, p.mem k v, e] with i hu hv hi
  apply nested (region k) q hu hv
  · linarith [mul_lt_mul_of_pos_left g.1 (Z.pos i)]
  intro j
  have m := mul_lt_mul_of_pos_left (hi j) (Z.pos i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at m ⊢
  linarith

lemma align {L} (d : Z.Linear D y H L) :
    Align (Z.shutter a X) z b (Z.test D y H) L where
  depth := p.depth
  height := p.height
  compare := by
    intro u h v t lt
    let f (u : ι → ℝ) (h : ℝ) (i) := D (y i + Z.ε i • u) (H i + Z.ε i * h)
    have g : Tendsto (fun i => gap (f v t i) (f u h i) / Z.ε i)
        W.f (𝓝 (L (v,t) - L (u,h))) := by
      apply ((d v t).sub (d u h)).congr'
      filter_upwards [compare k p q lt] with i hi
      rw [← sub_div, sub_sub_sub_cancel_right, ← gap_subtract hi]
    unfold test
    refine ⟨Z.see_mono (compare k p q lt),
      sub_nonneg.mp (ge_of_tendsto' g (fun i => div_nonneg (gap_nonneg ..) (Z.pos i).le)),
      tendsto_nhds_unique (Z.see_eGap (f v t) (f u h)) (ENNReal.tendsto_ofReal g)⟩
  lower := by
    intro u h t ht
    unfold test
    rw [← see_lower]
    apply see_congr
    filter_upwards [p.mem k u] with i hi
    rw [q.lowerD hi _ (mul_nonneg (Z.pos i).le ht), mul_sub, add_sub_assoc]
  chord := by
    intro u h v t r s hr hs he
    unfold test
    rw [← see_sup]
    apply see_mono
    filter_upwards [p.mem k u,p.mem k v] with i hu hv
    have e : s = 1-r := by linarith
    rw [show y i + Z.ε i • (r • u + s • v) =
        r • (y i + Z.ε i • u) + s • (y i + Z.ε i • v) by rw [e]; module,
      show H i + Z.ε i * (r*h + s*t) =
        r * (H i + Z.ε i * h) + s * (H i + Z.ε i * t) by rw [e]; ring]
    exact q.chord hu hv _ _ hr hs he

omit k p q in
/-- Spectral witness with the desired plane images. -/
structure Witness (Z : Zoom W) (D : (ι → ℝ) → ℝ → a.Pic X)
    (y : T → ι → ℝ) (H : T → ℝ) where
  spec : Spectrum (Z.shutter a X) ι
  eqn : spec.plane = Z.test D y H

lemma Witness.clear (w : Z.Witness D y H) {c} (g : Clear K D c) :
    w.spec.μ.real univ = c * simplexVol z b ∧ ∀ᵐ x ∂w.spec.μ, x ∈ domain z b := by
  obtain ⟨_,d,h⟩ := linear_clear k p g
  have v := align k p q d
  exact ⟨(v.mass _ w.eqn).trans h, v.supp _ w.eqn⟩

variable [W.CI] [StereoAPI.{0,u}]

lemma witness_exists {L} (d : Z.Linear D y H L) : Nonempty (Z.Witness D y H) := by
  obtain ⟨s,hs⟩ := (align k p q d).spectrum_exists
  exact ⟨⟨s,hs⟩⟩

lemma witness_clear {c} (g : Clear K D c) : Nonempty (Z.Witness D y H) := by
  obtain ⟨_,d,-⟩ := linear_clear k p g
  exact witness_exists k p q d

end Zoom

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
