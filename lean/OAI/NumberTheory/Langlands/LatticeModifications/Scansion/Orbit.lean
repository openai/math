module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Testing an integral via labels

Used for MS "equality of the resulting cycle coefficients" of mark:family.
Smooth algebraic representations or continuous Banach representations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

variable {G : Type*} [MeasurableSpace G] (μ : Measure G)

section
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def Reads (s : Set (W →ₗ[ℂ] ℂ)) (f : G → W) (v : W) : Prop :=
  ∀ ℓ ∈ s, Integrable (fun g => ℓ (f g)) μ ∧
    (∫ g, ℓ (f g) ∂μ) = ℓ v

end

variable [TopologicalSpace G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

lemma exists_reads_locallyConstant {W : Type*} [AddCommGroup W] [Module ℂ W] {f : G → W}
    (h : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ v : W, Reads μ Set.univ f v := by
  classical
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  have fin : (Set.range f).Finite := (hc.isCompact_range h.continuous).finite_of_discrete
  let s (w : W) := {g | f g = w}
  refine ⟨∑ w ∈ fin.toFinset, (μ.real (s w) : ℂ) • w, fun ℓ _ =>
    ⟨(h.comp ℓ).continuous.integrable_of_hasCompactSupport (hc.comp_left (map_zero _)), ?_⟩⟩
  let u (w : W) := (s w).indicator fun _ => ℓ w
  have cons (w : W) (g : G) : u w g = (if f g = w then ℓ (f g) else 0) := by
    by_cases e : f g = w
    · rw [ite_eq_left e, e]; exact Set.indicator_of_mem (s := s w) e _
    · rw [ite_eq_right e]; exact Set.indicator_of_notMem (s := s w) e _
  have eq (g : G) : ℓ (f g) = ∑ w ∈ fin.toFinset, u w g := by simp [cons]
  simp_rw [eq]
  rw [integral_finsetSum, map_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_indicator (h.isClopen_fiber w).isOpen.measurableSet, setIntegral_const,
      map_smul, Complex.coe_smul]

  · intro w _
    have : u w = (s w).indicator (ℓ ∘ f) := by
      funext g
      by_cases e : g ∈ s w
      · rw [cons, ite_eq_left (show f g = w from e), Set.indicator_of_mem e]
        rfl
      · rw [cons, ite_eq_right (show f g ≠ w from e), Set.indicator_of_notMem e]
    rw [this]
    exact ((h.comp ℓ).continuous.integrable_of_hasCompactSupport
      (hc.comp_left (map_zero _))).indicator (h.isClopen_fiber w).isOpen.measurableSet

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

def boundedTests : Set (W →ₗ[ℂ] ℂ) := {ℓ | Continuous ℓ}

lemma reads_integral [CompleteSpace W] {f : G → W} (h : Continuous f)
    (hc : HasCompactSupport f) :
    Reads μ boundedTests f (∫ g, f g ∂μ) := by
  intro ℓ hℓ
  exact ⟨((show Continuous ℓ from hℓ).comp h).integrable_of_hasCompactSupport
    (hc.comp_left (map_zero _)),
    (⟨ℓ, hℓ⟩ : W →L[ℂ] ℂ).integral_comp_comm (h.integrable_of_hasCompactSupport hc)⟩

end


section
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : Type*}

def CompactStep (f : G → ℂ) := IsLocallyConstant f ∧ HasCompactSupport f

/-- A condition for unified statements (both smooth and continuous coefficients).
`ρ` translates a weight `w`, `ev d` reads at a label (must separate).
`s` says which linear tests of W are allowed. -/
structure Clear (ρ : G → W → W) (ev : D → W →ₗ[ℂ] ℂ) (s : Set (W →ₗ[ℂ] ℂ)) : Prop where
  separates : ∀ v : W, (∀ d, ev d v = 0) → v = 0
  test : ∀ d, ev d ∈ s
  reads : ∀ {f : G → ℂ}, CompactStep f → ∀ w, ∃ v, Reads μ s (fun g => f g • ρ g w) v

/-- Coefficient: integrate translates against a kernel. -/
def chime (ρ : G → W → W) (s : Set (W →ₗ[ℂ] ℂ)) (f : G → ℂ) (w : W) : W :=
  Classical.epsilon (Reads μ s fun g => f g • ρ g w)

omit [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] in
lemma Clear.calc_chime {ρ : G → W → W} {ev : D → W →ₗ[ℂ] ℂ} {s : Set (W →ₗ[ℂ] ℂ)}
    (h : Clear μ ρ ev s) {f : G → ℂ} (hf : CompactStep f) (w : W) {ℓ} (hℓ : ℓ ∈ s) :
    Integrable (fun g => f g * ℓ (ρ g w)) μ ∧
    ℓ (chime μ ρ s f w) = ∫ g, f g * ℓ (ρ g w) ∂μ := by
  have H : Reads μ s (fun g => f g • ρ g w) (chime μ ρ s f w) :=
    Classical.epsilon_spec (h.reads hf w)
  obtain ⟨hi, e⟩ := H ℓ hℓ
  simp only [map_smul, smul_eq_mul] at hi e
  exact ⟨hi, e.symm⟩

lemma clear_smooth (ρ : G → W → W) (ev : D → W →ₗ[ℂ] ℂ)
    (h : ∀ w, IsLocallyConstant fun g => ρ g w)
    (he : ∀ v : W, (∀ d, ev d v = 0) → v = 0) :
    Clear μ ρ ev Set.univ :=
  ⟨he, fun _ => Set.mem_univ _, fun hf w =>
    exists_reads_locallyConstant μ (hf.1.comp₂ (h w) (· • ·)) hf.2.smul_right⟩

end

lemma clear_continuous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {D : Type*} (ρ : G → W → W) (ev : D → W →ₗ[ℂ] ℂ)
    (h : ∀ w, Continuous fun g => ρ g w) (hc : ∀ d, Continuous (ev d))
    (he : ∀ v : W, (∀ d, ev d v = 0) → v = 0) :
    Clear μ ρ ev boundedTests :=
  ⟨he, hc, fun hf w =>
    ⟨_, reads_integral μ (hf.1.continuous.smul (h w)) hf.2.smul_right⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion

end

/-!
# A compact orbital computation

Linear algebra of locally finite family coefficients, before Chow.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

open Classical in
/-- Coefficient in a translated family, at `y`, label `d`. -/
def profile {G X W D : Type*} [MeasurableSpace G] (μ : Measure G)
    [AddCommGroup W] [Module ℂ W] (K : X → X → G → ℂ) (ρ : G → W → W)
    (ev : D → W →ₗ[ℂ] ℂ) {I : Type*} [Fintype I] (x : I → X) (w : I → W)
    (y : X) (d : D) : ℂ :=
  ∑ i, ∫ g, K (x i) y g * ev d (ρ g (w i)) ∂μ


open Classical

variable {G X Y W D : Type*} [Group G] [TopologicalSpace G] [MulAction G Y]

/-- Orbit footprint constraints on a kernel. -/
structure ClearKernel (p : X → Y) (K : X → X → G → ℂ) : Prop where
  occurs (x y : X) : IsOpen {g : G | g • p x = p y} ∧ IsCompact {g : G | g • p x = p y}
  step (x y : X) : CompactStep (K x y)
  outside {x y : X} (g : G) : g • p x ≠ p y → K x y g = 0

variable (G) in
def zone (p : X → Y) (x : X) : Quotient (MulAction.orbitRel G Y) := Quotient.mk _ (p x)

variable [MeasurableSpace G] {μ : Measure G}
variable {K : X → X → G → ℂ} {p : X → Y}

omit [TopologicalSpace G] in
private lemma footprint [MeasurableMul G] [μ.IsMulRightInvariant] (x y : X) :
    μ.real {g : G | g • p x = p y} =
    if zone G p x = zone G p y then μ.real {g : G | g • p y = p y} else 0 := by
  have crit : zone G p y = zone G p x ↔ ∃ g : G, g • p x = p y :=
    Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)
  split
  next h =>
    obtain ⟨j, hj⟩ := crit.mp h.symm
    simp only [measureReal_def]
    rw [← measure_preimage_mul_right μ j {g : G | g • p x = p y}]
    simp [mul_smul, hj]
  next h =>
    have : {g : G | g • p x = p y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun g e => h (crit.mpr ⟨g,e⟩).symm)
    simp [this]

lemma ClearKernel.positive (h : ClearKernel p K) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (x : X) : 0 < μ.real {g : G | g • p x = p x} :=
  ENNReal.toReal_pos ((h.occurs x x).1.measure_pos μ ⟨1, one_smul ..⟩).ne'
    (h.occurs x x).2.measure_lt_top.ne

variable [AddCommGroup W] [Module ℂ W] {ρ : G → W → W} {ev : D → W →ₗ[ℂ] ℂ}
variable {s : Set (W →ₗ[ℂ] ℂ)} {I : Type*} [Fintype I]

variable (μ K ρ s) in
/-- Coefficient vector (an element of the weight module). -/
def refrain (x : I → X) (w : I → W) (y : X) : W :=
  ∑ i, chime μ ρ s (K (x i) y) (w i)

lemma ClearKernel.refrain_eval (h : ClearKernel p K) (he : Clear μ ρ ev s)
    (x : I → X) (w : I → W) (y : X) (d : D) :
    ev d (refrain μ K ρ s x w y) = profile μ K ρ ev x w y d := by
  rw [refrain, map_sum, profile]
  exact Finset.sum_congr rfl fun i _ =>
    (he.calc_chime _ (h.step (x i) y) (w i) (he.test d)).2

variable [MeasurableMul G] [OpensMeasurableSpace G] [μ.IsMulRightInvariant]

lemma ClearKernel.catchphrase (h : ClearKernel p K) (he : Clear μ ρ ev s)
    (x : I → X) (w : I → W) (y : X) (b : W →ₗ[ℂ] ℂ) (hb : b ∈ s)
    (c : I → ℂ)
    (hc : ∀ i (g : G), g • p (x i) = p y → K (x i) y g * b (ρ g (w i)) = c i) :
    b (refrain μ K ρ s x w y) =
      μ.real {g : G | g • p y = p y} • ∑ i with zone G p (x i) = zone G p y, c i := by
  rw [refrain, map_sum, Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have E : (fun g => K (x i) y g * b (ρ g (w i))) =
      {g : G | g • p (x i) = p y}.indicator fun _ => c i := by
    funext g
    by_cases hm : g ∈ {g : G | g • p (x i) = p y}
    · rw [Set.indicator_of_mem hm, hc i g hm]
    · rw [Set.indicator_of_notMem hm, h.outside g (show g • p (x i) ≠ p y from hm), zero_mul]
  rw [(he.calc_chime _ (h.step (x i) y) (w i) hb).2, E,
    integral_indicator (h.occurs (x i) y).1.measurableSet, setIntegral_const, footprint]
  split
  · rfl
  · rw [smul_zero, zero_smul]

theorem ClearKernel.cancel (h : ClearKernel p K) (he : Clear μ ρ ev s)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (x : I → X) (w : I → W)
    (vanish : ∀ i d, profile μ K ρ ev x w (x i) d = 0)
    (c : I → ℂ)
    (hc : ∀ j : I, ∃ b ∈ s, ∀ i (g : G),
      g • p (x i) = p (x j) → K (x i) (x j) g * b (ρ g (w i)) = c i) :
    ∑ i, c i = 0 := by
  let z i := zone G p (x i)
  have zin : ∀ i ∈ Finset.univ, z i ∈ Finset.univ.image z := fun _ hi =>
    Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to zin]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,hj⟩ := hc j
  have E : refrain μ K ρ s x w (x j) = 0 := he.separates _ fun d => by
    rw [h.refrain_eval he, vanish]
  have H := (h.catchphrase he x w (x j) b hb c hj).symm
  rw [E,map_zero] at H
  exact (smul_eq_zero.mp H).resolve_left (h.positive _).ne'

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion
