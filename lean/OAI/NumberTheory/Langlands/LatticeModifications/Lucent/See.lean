module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Zoom

/-!
Zoom respects operations and converts normalized gap limits.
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

namespace Zoom
variable {x y : T → a.Pic X}

lemma see_mono (h : ∀ᶠ i in W.f, x i ≤ y i) : Z.see a X x ≤ Z.see a X y :=
  (Z.mix a).blend_mono h

lemma see_congr (h : ∀ᶠ i in W.f, x i = y i) : Z.see a X x = Z.see a X y :=
  (Z.mix a).blend_congr (h.mono fun _ hi => congrArg _ hi)

variable (x y)

lemma see_sup : Z.see a X (fun i => x i ⊔ y i) = Z.see a X x ⊔ Z.see a X y :=
  (Z.mix a).blend_sup _ _

lemma see_inf : Z.see a X (fun i => x i ⊓ y i) = Z.see a X x ⊓ Z.see a X y :=
  (Z.mix a).blend_inf _ _

lemma see_bot : Z.see a X (fun _ => ⊥) = ⊥ :=
  (Z.mix a).blend_bot

lemma see_lower (t) :
    Z.see a X (fun i => lower (Z.ε i * t) (x i)) =
      ((Z.shutter a X).op t).push (Z.see a X x) :=
  (Z.mix a).blend_push_op _ _

lemma see_eGap :
    Tendsto (fun i => ENNReal.ofReal (gap (x i) (y i) / Z.ε i)) W.f
      (𝓝 ((elen _).eGap (Z.see a X x) (Z.see a X y))) := by
  simp only [ENNReal.ofReal_div_of_pos (Z.pos _), Snapshot.ofReal_gap]
  exact (Z.mix a).blend_eGap _ _

lemma see_gap (h : (elen _).eGap (Z.see a X x) (Z.see a X y) ≠ ⊤) :
    Tendsto (fun i => gap (x i) (y i) / Z.ε i) W.f
      (𝓝 (((elen _).eGap (Z.see a X x) (Z.see a X y)).toReal)) := by
  apply ((ENNReal.tendsto_toReal h).comp (Z.see_eGap x y)).congr
  exact fun i => ENNReal.toReal_ofReal (div_nonneg (gap_nonneg ..) (Z.pos i).le)

variable {x y}

lemma see_le_iff :
    Z.see a X x ≤ Z.see a X y ↔ Tendsto (fun i => gap (x i) (y i) / Z.ε i) W.f (𝓝 0) := by
  rw [← (elen_faithful _).eGap_eq_zero]
  constructor
  · intro h
    have t := Z.see_gap x y (by rw [h]; exact ENNReal.zero_ne_top)
    rwa [h, ENNReal.toReal_zero] at t
  · intro t
    exact (tendsto_nhds_unique (Z.see_eGap _ _) (ENNReal.tendsto_ofReal t)).trans ENNReal.ofReal_zero

end Zoom
omit [Serre.Available.{u}]

variable {ι : Type} {K : Set (ι → ℝ)}
  {z : ι → ℝ} {b : ℝ} {y : T → ι → ℝ} {H R : T → ℝ}

/--
A spot aimed at (z,b). The scale R is the multiplier on zoom centers
needed to converge there; we don't require `z ∈ K` itself.

"Tight" component permits *any* neighborhood assignment depending on
the center. This even works for boundary extraction by choosing the zoom
tolerance on an inner ultrafilter after the centers are fixed.
-/
structure Aim (K : Set (ι → ℝ)) (z : ι → ℝ) (b : ℝ) (y : T → ι → ℝ) (H R : T → ℝ) :
    Prop where
  depth : ∀ i, 0 < z i
  height : 0 < b
  scale i : 0 < R i
  point : Tendsto (fun i => R i • y i) W.f (𝓝 z)
  fee : Tendsto (fun i => R i * H i) W.f (𝓝 b)
  thin : Tendsto (fun i => R i * Z.ε i) W.f (𝓝 0)
  tight (g : (ι → ℝ) → Set (ι → ℝ)) (hg : ∀ x ∈ K, g x ∈ 𝓝 x) (u : ι → ℝ) :
    ∀ᶠ i in W.f, y i ∈ K ∧ y i + Z.ε i • u ∈ g (y i)

namespace Aim
variable {Z} (p : Aim Z K z b y H R)
include p

lemma point_add (u : ι → ℝ) :
    Tendsto (fun i => R i • (y i + Z.ε i • u)) W.f (𝓝 z) := by
  simp only [smul_add, smul_smul]
  simpa only [zero_smul, add_zero] using p.point.add (p.thin.smul (tendsto_const_nhds (x := u)))

lemma fee_add (h : ℝ) :
    Tendsto (fun i => R i * (H i + Z.ε i * h)) W.f (𝓝 b) := by
  simp only [mul_add, ← mul_assoc]
  simpa only [zero_mul, add_zero] using p.fee.add (p.thin.mul_const h)

lemma pos (h) : ∀ᶠ i in W.f, 0 < H i + Z.ε i * h :=
  ((p.fee_add h).eventually_const_lt p.height).mono fun i => (mul_pos_iff_of_pos_left (p.scale i)).mp

lemma mem (k : GoodCone K) (u) : ∀ᶠ i in W.f, y i + Z.ε i • u ∈ K :=
  (p.tight (fun _ => K) (fun _ => k.isOpen.mem_nhds) u).mono fun _ => And.right

lemma center : ∀ᶠ i in W.f, y i ∈ K :=
  (p.tight (fun _ => univ) (fun _ _ => univ_mem) 0).mono fun _ => And.left

lemma wide (k : GoodCone K) (thin : Tendsto Z.ε W.f (𝓝 0))
    (bounded : ∃ B, ∀ᶠ i in W.f, H i ≤ B) : Z.Wide K y H :=
  ⟨fun u h => (p.mem k u).and (p.pos h), bounded, thin⟩

lemma reaim {B : ℝ} (hB : 0 < B) : Aim Z K z B y (fun i => B / R i) R :=
  { p with
    height := hB
    fee := tendsto_const_nhds.congr fun i => (mul_div_cancel₀ B (p.scale i).ne').symm }

omit p in
lemma fixed (k : GoodCone K) (thin : Tendsto Z.ε W.f (𝓝 0)) (hz : z ∈ K) (hb : 0 < b) :
    Aim Z K z b (fun _ => z) (fun _ => b) (fun _ => 1) := by
  refine ⟨k.pos hz, hb, fun _ => one_pos, ?_, ?_, ?_, ?_⟩
  · simpa only [one_smul] using (tendsto_const_nhds (x := z) (f := W.f))
  · simpa only [one_mul] using (tendsto_const_nhds (x := b) (f := W.f))
  · simpa
  · intro g hg u
    have t := (thin.smul (tendsto_const_nhds (x := u))).const_add z
    rw [zero_smul, add_zero] at t
    exact (Eventually.of_forall fun _ => hz).and (t (hg z hz))
end Aim

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
