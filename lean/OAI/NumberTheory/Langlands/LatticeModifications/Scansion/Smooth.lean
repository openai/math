module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Orbit
public import OAI.Topology.Langlands.CompactOpen
public import Mathlib.MeasureTheory.Group.Measure
public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Sound
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averaging continuous weights
-/

@[expose] public section

open OAI.Topology.Langlands

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {ρ : G →* Module.End ℂ W}

structure Playable (ρ : G →* Module.End ℂ W) : Prop where
  orbit (w : W) : Continuous fun g => ρ g w
  bound (g : G) (w : W) : ‖ρ g w‖ ≤ ‖w‖

variable [MeasurableSpace G] (μ : Measure G) {f : G → ℂ}
variable [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

namespace Playable

lemma integrable (h : Playable ρ) (hf : CompactStep f) (w : W) :
    Integrable (fun g => f g • ρ g w) μ :=
  (hf.1.continuous.smul (h.orbit w)).integrable_of_hasCompactSupport hf.2.smul_right

def beat (h : Playable ρ) (hf : CompactStep f) : W →ₗ[ℂ] W where
  toFun w := ∫ g, f g • ρ g w ∂μ
  map_add' v w := by
    simp only [map_add, smul_add, integral_add (h.integrable μ hf v) (h.integrable μ hf w)]
  map_smul' c v := by simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply]


lemma beat_eq (h : Playable ρ) (hf : CompactStep f) (w : W) :
    h.beat μ hf w = ∫ g, f g • ρ g w ∂μ := rfl

lemma norm_beat (h : Playable ρ) (hf : CompactStep f) (w : W) :
    ‖h.beat μ hf w‖ ≤ (∫ g, ‖f g‖ ∂μ) * ‖w‖ := by
  rw [beat_eq, ← integral_mul_const]
  have hi : Integrable f μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
  exact Filter.Eventually.of_forall fun g => (norm_smul_le ..).trans
    (mul_le_mul_of_nonneg_left (h.bound g w) (norm_nonneg _))

lemma beat_continuous (h : Playable ρ) (hf : CompactStep f) :
    Continuous (h.beat μ hf) :=
  ((h.beat μ hf).mkContinuous _ (h.norm_beat μ hf)).continuous

lemma beat_right [MeasurableMul G] [μ.IsMulRightInvariant]
    (h : Playable ρ) (hf : CompactStep f) (w : W) (j : G) (e : ∀ g, f (g*j) = f g) :
    h.beat μ hf (ρ j w) = h.beat μ hf w := by
  rw [beat_eq, beat_eq, ← integral_mul_right_eq_self (fun g => f g • ρ g w) j]
  simp only [e, map_mul, Module.End.mul_apply]

variable [CompleteSpace W]
lemma beat_test {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (h : Playable ρ) (hf : CompactStep f) (w : W) (ℓ : W →ₗ[ℂ] Z) (hc : Continuous ℓ) :
    ℓ (h.beat μ hf w) = ∫ g, f g • ℓ (ρ g w) ∂μ := by
  have H : (∫ g, ℓ (f g • ρ g w) ∂μ) = ℓ (h.beat μ hf w) :=
    (⟨ℓ,hc⟩ : W →L[ℂ] Z).integral_comp_comm (h.integrable μ hf w)
  simpa only [map_smul] using H.symm

lemma beat_left [MeasurableMul G] [μ.IsMulLeftInvariant]
    (h : Playable ρ) (hf : CompactStep f) (w : W) (j : G) (e : ∀ g, f (j*g) = f g) :
    ρ j (h.beat μ hf w) = h.beat μ hf w := by
  have hc : Continuous (ρ j) := ((ρ j).mkContinuous 1 (fun v => by rw [one_mul]; exact h.bound j v)).continuous
  rw [h.beat_test μ hf w (ρ j) hc, beat_eq,
    ← integral_mul_left_eq_self (fun g => f g • ρ g w) j]
  simp only [e, map_mul, Module.End.mul_apply]


variable {K : Subgroup G} [IsTopologicalGroup G]

def blanket (K : Subgroup G) : G → ℂ := (K : Set G).indicator fun _ => 1

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
lemma blanket_step (hK : IsCO K) : CompactStep (blanket K) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    by_cases hg : g ∈ (K : Set G)
    · filter_upwards [hK.isOpen.mem_nhds hg] with j hj
      rw [blanket, Set.indicator_of_mem hj, Set.indicator_of_mem hg]
    · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hg] with j hj
      rw [blanket,Set.indicator_of_notMem (show j ∉ (K:Set G) from hj),Set.indicator_of_notMem hg]
  · exact HasCompactSupport.of_support_subset_isCompact hK.isCompact
      (fun _ hn => by_contra fun hh => hn (Set.indicator_of_notMem hh _))

def soothe (h : Playable ρ) (hK : IsCO K) (w : W) : W :=
  (μ.real K : ℂ)⁻¹ • h.beat μ (blanket_step hK) w

lemma soothe_invar [MeasurableMul G] [μ.IsMulLeftInvariant]
    (h : Playable ρ) (hK : IsCO K) (w : W) {j} (hj : j ∈ K) :
    ρ j (h.soothe μ hK w) = h.soothe μ hK w := by
  rw [soothe, map_smul, beat_left]
  intro g
  classical
  simp [blanket, Set.indicator_apply, K.mul_mem_cancel_left hj]


lemma soothe_lc [MeasurableMul G] [μ.IsMulLeftInvariant]
    (h : Playable ρ) (hK : IsCO K) (w : W) :
    IsLocallyConstant fun j => ρ j (h.soothe μ hK w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro j
  have memj : j⁻¹ * j ∈ K := by simp
  filter_upwards [((show Continuous fun g => j⁻¹ * g by fun_prop).tendsto j)
    (hK.isOpen.mem_nhds memj)] with i hi
  rw [← mul_inv_cancel_left j i, map_mul, Module.End.mul_apply,
    h.soothe_invar μ hK w (show j⁻¹*i ∈ K from hi)]

lemma soothe_test [μ.IsOpenPosMeasure]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (h : Playable ρ) (hK : IsCO K) (w : W) (ℓ : W →ₗ[ℂ] Z)
    (hc : Continuous ℓ) (e : ∀ j ∈ K, ℓ (ρ j w) = ℓ w) :
    ℓ (h.soothe μ hK w) = ℓ w := by
  have eq : (fun j => blanket K j • ℓ (ρ j w)) = (K : Set G).indicator fun _ => ℓ w := by
    funext j
    by_cases hj : j ∈ (K : Set G)
    · rw [blanket, Set.indicator_of_mem hj, Set.indicator_of_mem hj, one_smul, e j hj]
    · rw [blanket, Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, zero_smul]
  have pos : 0 < μ.real K := ENNReal.toReal_pos
    (hK.isOpen.measure_pos μ ⟨_,K.one_mem⟩).ne' hK.isCompact.measure_lt_top.ne
  rw [soothe, map_smul, h.beat_test μ _ w ℓ hc, eq, integral_indicator hK.isOpen.measurableSet,
    setIntegral_const, ← Complex.coe_smul, inv_smul_smul₀]
  exact Complex.ofReal_ne_zero.mpr pos.ne'

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Playable

end

/-!
# Smoothening

Replacing weights by compact-open averages preserves the resulting family cycle
coefficients. In particular algebraic transfers on families can be checked on smooth
weights (even if one includes continuous-weight families).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

open CategoryTheory AG Space
open Classical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]

section
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]

def voiced (ρ : G →* Module.End ℂ W) : Submodule ℂ W where
  carrier := {w | IsLocallyConstant fun g => ρ g w}
  zero_mem' := by
    show IsLocallyConstant _
    simp only [map_zero]
    exact IsLocallyConstant.of_constant _ (by intros; rfl)
  add_mem' := by
    rintro x y (hx : IsLocallyConstant _) (hy : IsLocallyConstant _)
    show IsLocallyConstant _
    simp only [map_add]
    exact hx.comp₂ hy (· + ·)
  smul_mem' := by
    rintro c x (hx : IsLocallyConstant _)
    show IsLocallyConstant _
    simp only [map_smul]
    exact hx.comp (_ • ·)

def voicedAction (ρ : G →* Module.End ℂ W) (j : G) (w : voiced ρ) : voiced ρ :=
  ⟨ρ j w, by
    show IsLocallyConstant _
    have t : Continuous (fun g => g*j) := by fun_prop
    have hx : IsLocallyConstant (fun g => ρ g w) := w.2
    intro s
    simpa only [← Set.preimage_comp, Function.comp_def, map_mul, Module.End.mul_apply] using
      (hx s).preimage t⟩

lemma voiced_smooth (ρ : G →* Module.End ℂ W) (w : voiced ρ) :
    IsLocallyConstant fun j => voicedAction ρ j w := by
  have hx : IsLocallyConstant (fun g => ρ g w) := w.2
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun j =>
    (hx.eventually_eq j).mono fun _ e => Subtype.ext e

end

namespace Window

variable [ChowBM k] {F : Window p k n E} {a : ℕ}
variable {μ : Measure F.Group}
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]
variable {W D I : Type*} [Fintype I]

theorem Covariant.cancel_lc [BMLaws (Space k)] [CycleAPI k] [Good (pt k)]
    [AddCommGroup W] [Module ℂ W]
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : F.Group →* Module.End ℂ W) (ev : D → W →ₗ[ℂ] ℂ)
    {f : ∀ a, CH (F.part a) →+ (W →ₗ[ℂ] M)}
    (hc : F.Covariant (fun g => ρ g) f) (hr : F.Ready)
    (sep : ∀ v, (∀ d, ev d v = 0) → v = 0)
    (x : I → (F.part a).Pt) (w : I → W) (hl : ∀ i, IsLocallyConstant fun g => ρ g (w i))
    (hv : ∀ i d, F.audible μ (fun g => ρ g) ev x w (x i) d = 0) :
    ∑ i, f a (cl _ (x i)) (w i) = 0 := by
  let f' (a : ℕ) : CH (F.part a) →+ (voiced ρ →ₗ[ℂ] M) := {
    toFun v := f a v ∘ₗ (voiced ρ).subtype
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intros; rw [map_add]; rfl
  }
  have hc' : F.Covariant (voicedAction ρ) f' := fun a b g h v m => hc a b g h v m
  exact hc'.cancel hr (clear_smooth μ _ (fun d => ev d ∘ₗ (voiced ρ).subtype)
    (voiced_smooth ρ) (fun v h => Subtype.ext (sep v h))) x (fun i => ⟨w i,hl i⟩) hv

variable [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
variable {ρ : F.Group →* Module.End ℂ W}

lemma Quiet.audible_soothe (h : F.Quiet) (hp : Playable ρ)
    (ev : D → W →ₗ[ℂ] ℂ) (hc : ∀ d, Continuous (ev d))
    {K : Subgroup F.Group} (hK : IsCO K) (hk : ∀ j ∈ K, F.still a j)
    (x : I → (F.part a).Pt) (w : I → W) {b : ℕ} (y : (F.part b).Pt) (d : D) :
    F.audible μ (fun g => ρ g) ev x (fun i => hp.soothe μ hK (w i)) y d =
      F.audible μ (fun g => ρ g) ev x w y d := by
  unfold audible
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf := h.note_step (x i) y
  simp only [← smul_eq_mul]
  rw [← hp.beat_test μ hf _ _ (hc d), ← hp.beat_test μ hf _ _ (hc d)]
  apply congrArg
  apply hp.soothe_test μ hK _ _ (hp.beat_continuous μ hf)
  intro j hj
  apply hp.beat_right μ hf
  intro g
  apply note_eq
  rw [move_mul, ← Category.assoc, hk j hj]

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window
