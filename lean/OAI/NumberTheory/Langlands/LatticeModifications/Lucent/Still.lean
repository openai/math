module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Float

/-!
Tangent measures at fixed interior centers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


namespace Spectrum
open MeasureTheory

variable {ι : Type} [Fintype ι] {C : Ac} [Abel C] [EMeasured C] {X : C}
    {a : Shutter X} (S : Spectrum a ι)

lemma gap_plane (y : ι → ℝ) (h : ℝ) :
    (elen C).eGap (S.plane y h) (S.plane 0 0) =
      ∫⁻ x, ENNReal.ofReal (h - y ⬝ᵥ x) ∂S.μ := by
  rw [S.eGap (S.read_plane y h) (S.read_const 0)]
  simp only [sub_zero]
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => max (h-y ⬝ᵥ x) 0)
    ((S.integrable (S.read_plane y h)).sup (integrable_const 0))
    (Eventually.of_forall fun _ => le_sup_right)]
  simp

end Spectrum
universe u
open Filter Set Crystal MeasureTheory
open scoped ENNReal

variable {T : Type} {W : UFrame T}
  {I : Type u} {U : UFrame I} {a : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i} (Z : Zoom W)

variable {ι F : Type} [Fintype ι] {K : Set (ι → ℝ)} {z : ι → ℝ} {b c : ℝ}
  {D : Chart ι F (a.Pic X)} {s : F}

namespace Zoom

variable {D₀ : (ι → ℝ) → ℝ → a.Pic X}

abbrev Fixed (D₀ : (ι → ℝ) → ℝ → a.Pic X) (z : ι → ℝ) (b : ℝ) :=
  Z.Witness D₀ (fun _ => z) (fun _ => b)

variable (thin : Tendsto Z.ε W.f (𝓝 0)) (k : GoodCone K)
  (q : Outline K D₀)
include thin k q

lemma fixed_mass (p : Center K D₀ z b) (w : Z.Fixed D₀ z b) :
    HasDerivAt (fun h => gap (D₀ z h) ⊥) (w.spec.μ.real univ) b ∧
      ∀ᵐ x ∂w.spec.μ, x ∈ domain z b := by
  obtain ⟨_,d,h⟩ := Z.linear_fixed thin p
  have a := align k (Aim.fixed k thin p.depth p.pos) q d
  rw [a.mass _ w.eqn]
  exact ⟨h, a.supp _ w.eqn⟩

lemma fixed_foot (p : Center K D₀ z b) (w : Z.Fixed D₀ z b) (g : Solid D₀ z b)
    (y) (hy : y ∈ K) : Foot w.spec.μ y (fun h => gap (D₀ y h) ⊥) := by
  intro h
  rw [← w.spec.gap_plane, w.eqn]
  unfold test
  simp only [mul_zero, smul_zero, add_zero]
  apply le_of_tendsto (Z.see_eGap _ _)
  filter_upwards [thin.eventually_lt_const zero_lt_one] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (Z.pos i), mul_comm (gap _ ⊥)]
  exact g.bound k q p.depth hy h (Z.pos i) hi

variable [W.CI] [StereoAPI.{0,u}]

lemma fixed_exists (p : Center K D₀ z b) : Nonempty (Z.Fixed D₀ z b) := by
  obtain ⟨_,d,-⟩ := Z.linear_fixed thin p
  exact witness_exists k (Aim.fixed k thin p.depth p.pos) q d

omit q
variable (Q : Outline K (D s)) (P : Pays K D)
include P Q

theorem mosaic : Nonempty (Mosaic K (D s)) := by
  let f {z b} (p : Center K (D s) z b) := (Z.fixed_exists thin k Q p).some
  exact ⟨{
    μ := fun p => (f p).spec.μ
    fin := fun p => (f p).spec.finite
    mass := fun p => (Z.fixed_mass thin k Q p (f p)).1
    supp := fun p => (Z.fixed_mass thin k Q p (f p)).2
    step := fun p p' _ => moves (f p') (f p) P
      (Aim.fixed k thin p'.depth p'.pos) Q (Aim.fixed k thin p.depth p.pos)
    foot := fun p => Z.fixed_foot thin k Q p (f p)
  }⟩

end Zoom

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
