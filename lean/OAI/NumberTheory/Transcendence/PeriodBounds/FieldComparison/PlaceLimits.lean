module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.EmbeddingLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Ultralimits
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ExpectedCost
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Disintegration
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Charge
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ColumnSamples

/-!
## Passing to a limit, one rational place at a time

For a fixed charge, the stage distributions of exact prices have a
joint limit with the choice of embedding. This limit law inherits
stationarity and mirror symmetry; support-wise price bounds survive
at every point.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

open Sight Vane

/-! ### Vane stage spaces and trial functions -/

namespace Sample

variable {K : Type} [Field K] [NumberField K] {b : ConicProfile K} {t : ℝ}
variable {X : Type} [Finite X] [Nonempty X]
variable {v : RPlace}

def slide (z : Plane) : C(Drop K v t, Drop K v t) :=
  ⟨fun d => ⟨d.1, shift d.1 z d.2⟩,
    continuous_sigma_iff.mpr fun τ => continuous_sigmaMk.comp (shift τ z).continuous⟩

def echo : C(Drop K none t, Drop K none t) :=
  ⟨fun d => ⟨mirror d.1, Thermal.conjugate d.2⟩,
    continuous_sigma_iff.mpr fun τ =>
      (continuous_sigmaMk (σ := fun τ => Piece (v := none) τ t)
        (i := mirror τ)).comp Thermal.continuous_conjugate⟩

lemma trial_slide (z : Plane) (d : Drop K v t) (L : Layout Plane X) (x : X → K) :
    trial L x (slide z d) = trial (L.map (z + ·)) x d := by
  cases v
  · exact Thermal.translate_log d.2 z L (d.1 ∘ x)
  · rename_i p
    let := coldNorm p d.1
    exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate_log d.2 z L x

section
-- mirrored trial value (any field)
variable {F : Type} [Field F]

lemma reflect (τ : F →+* ℂ) (P : Thermal t) (L : Layout Plane X) (x : X → F) :
    P.conjugate.log L (mirror τ ∘ x) = P.log L (τ ∘ x) := by
  unfold Thermal.log
  rw [Thermal.conjugate_ρ, show starRingEnd ℂ ∘ mirror τ ∘ x = τ ∘ x
    from funext fun _ => star_star _]

end

variable (D : Portion b t)

variable (σ : K →+* completedAt v)

lemma support : (law D σ).support ∈ ae (law D σ) := by
  cases v
  · exact D.ae_support σ
  · rename_i p
    let := coldNorm p σ
    have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    exact (D.finiteAt p σ).ae_support

lemma invariant (z : Plane) : (law D σ).map (shift σ z) = law D σ := by
  cases v
  · exact (D.kind σ).invariant z
  · rename_i p
    let := coldNorm p σ
    exact (D.finiteAt p σ).invariant z

lemma int (f : C(Drop K v t, ℝ)) : Integrable (fun P => f ⟨σ, P⟩) (law D σ) :=
  (continuous_sigma_iff.mp f.continuous σ).integrable_of_hasCompactSupport (.of_compactSpace _)

def expt : C(Drop K v t, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ σ, (∫ P, f ⟨σ, P⟩ ∂(law D σ)) ∂(sky K v)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, integral_add (int D _ f) (int D _ g)]
    exact integral_add .of_finite .of_finite
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, integral_smul, RingHom.id_apply]

lemma expt_eq (f : C(Drop K v t, ℝ)) :
    expt D f = ∫ σ, (∫ P, f ⟨σ, P⟩ ∂(law D σ)) ∂(sky K v) := rfl

def band : Stage (Drop K v t) where
  mean := expt D
  const _ := by simp [expt_eq]
  good := {d | d.2 ∈ (law D d.1).support}
  upper f := by
    obtain ⟨τ, h⟩ := exists_integral_le (μ := sky K v)
      (f := fun σ => ∫ P, f ⟨σ, P⟩ ∂(law D σ)) .of_finite
    obtain ⟨P, hP, e⟩ := exists_notMem_null_integral_le (int D τ f)
      (mem_ae_iff.mp (support D τ))
    exact ⟨⟨τ, P⟩, not_not.mp hP, h.trans e⟩

lemma slide_mean (z : Plane) (f : C(Drop K v t, ℝ)) :
    expt D (f.comp (slide z)) = expt D f := by
  rw [expt_eq, expt_eq]
  congr 1
  funext τ
  nth_rw 2 [← invariant D τ z]
  exact (integral_map (shift τ z).continuous.measurable.aemeasurable
    (continuous_sigma_iff.mp f.continuous τ).aestronglyMeasurable).symm

lemma echo_mean (f : C(Drop K none t, ℝ)) : expt D (f.comp echo) = expt D f := by
  have h (τ : K →+* ℂ) : (law (v := none) D τ).map Thermal.conjugate =
      (law (v := none) D (mirror τ) : Measure (Thermal t)) := D.mirror τ
  rw [expt_eq, expt_eq]
  nth_rw 2 [← (sky_mirror (K := K)).map_eq]
  rw [integral_map sky_mirror.measurable.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  congr 1
  funext τ
  rw [← h τ]
  exact (integral_map Thermal.continuous_conjugate.measurable.aemeasurable
    (continuous_sigma_iff.mp f.continuous (mirror τ)).aestronglyMeasurable).symm

end Sample

open Sample

variable {v : RPlace} {t : ℝ} {X : Type} [Finite X] [Nonempty X]

/-- Translate a joint sample. -/
def move (z : Plane) : C(Duo v t, Duo v t) :=
  ⟨fun d => (d.1, d.2.translate z), continuous_fst.prodMk
    ((Warm.continuous_translate z).comp continuous_snd)⟩

lemma continuous_mirror : Continuous (mirror : Air none → Air none) :=
  (point_emb none).continuous_iff.mpr (continuous_pi fun x =>
    Complex.continuous_conj.comp (point_eval none x))

/-- Reflect a joint sample. -/
def swapEmbeddings : C(Duo none t, Duo none t) :=
  ⟨fun d => (mirror d.1, Thermal.conjugate d.2),
    (continuous_mirror.comp continuous_fst).prodMk
      (Thermal.continuous_conjugate.comp continuous_snd)⟩

lemma Probe.continuous_eval (q : Probe v) : Continuous (q.eval (t := t)) := by
  refine continuous_iff_continuousAt.mpr fun d =>
    ((q.cont (d.1 ∘ q.coeff)).comp
      (continuous_pi fun i => continuous_trial (v := v) (t := t) (q.tensor i) (q.layout i))
      ).continuousAt.congr ?_
  filter_upwards [(continuous_fst.continuousAt (x := d)).eventually (stable v q.coeff _)]
    with d' e
  simp only [Probe.eval, Function.comp_apply, e]

def Probe.rate (q : Probe v) (F : Fields) (n : ℕ) :
    C(Drop (F.K n) v t, ℝ) :=
  ⟨fun d => q.test (d.1 ∘ F.rep n ∘ q.coeff)
    (fun i => trial (q.layout i) (F.rep n ∘ q.tensor i) d),
    continuous_sigma_iff.mpr fun τ =>
      (q.cont (τ ∘ F.rep n ∘ q.coeff)).comp (continuous_pi fun i =>
        continuous_sigma_iff.mp (trial (q.layout i) (F.rep n ∘ q.tensor i)).continuous τ)⟩

lemma Probe.stage_eq (q : Probe v) {F : Fields} {n} {b : ConicProfile (F.K n)}
    (D : Portion b t) : q.stage F D = expt D (q.rate F n) := by
  rw [expt_eq, integral_sky]
  cases v <;> rfl

/-! ### Existence of limit laws by Vane -/

namespace SweepEstimates

variable (r : SweepEstimates)

abbrev Samples (v : RPlace) (t : ℝ) :=
  ∀ n, Drop (r.F.K n) v t

/-- Sample-wise convergence to a joint price/embedding. -/
structure Near (s : r.Samples v t) (d : Duo v t) : Prop where
  fst : d.1 = r.limit (fun n => (s n).1)
  price {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y) (x : Y → qbar) :
    Tendsto (fun n => trial L (r.F.rep n ∘ x) (s n)) r.U
      (𝓝 (d.2.log L (d.1 ∘ x)))

variable {r} {s : r.Samples v t} {d : Duo v t}

lemma Near.unique (h : r.Near s d) {e} (g : r.Near s e) : d = e :=
  duo_ext (h.fst.trans g.fst.symm) fun _ _ =>
    tendsto_nhds_unique (h.price ..) (g.price ..)

lemma Near.move (h : r.Near s d) (z : Plane) :
    r.Near (fun n => slide z (s n)) (move z d) := by
  refine ⟨h.fst, fun L x => ?_⟩
  change Tendsto _ _ (𝓝 ((d.2.translate z).log L (d.1 ∘ x)))
  simp only [trial_slide, Warm.log, Warm.translate_ρ]
  exact h.price _ _

lemma Near.flip {s : r.Samples none t} {d : Duo none t} (h : r.Near s d) :
    r.Near (fun n => echo (s n)) (swapEmbeddings d) := by
  refine ⟨?_, fun L x => ?_⟩
  · change mirror d.1 = _
    rw [h.fst]
    refine RingHom.ext fun y => ?_
    obtain ⟨n, l, u⟩ := ((r.fixed_one (fun n => (s n).1) y).and
      (r.fixed_one (fun n => (echo (s n)).1) y)).exists
    exact (congrArg (starRingEnd ℂ) l.symm).trans u
  · change Tendsto _ _ (𝓝 ((Thermal.conjugate d.2).log L (mirror d.1 ∘ x)))
    rw [reflect]
    exact (h.price L x).congr fun n => (reflect (s n).1 (s n).2 L _).symm

lemma Near.rate (h : r.Near s d) (q : Probe v) :
    Tendsto (fun n => q.rate r.F n (s n)) r.U (𝓝 (q.eval d)) := by
  refine (((q.cont (d.1 ∘ q.coeff)).tendsto _).comp
    (tendsto_pi_nhds.mpr (fun i => h.price (q.layout i) (q.tensor i)))).congr' ?_
  filter_upwards [r.fixed (fun n => (s n).1) q.coeff] with n e
  rw [← h.fst] at e
  rw [Function.comp_apply, ← e]
  rfl

variable {b : ∀ n, ConicProfile (r.F.K n)} {B : ConicProfile qbar} (D : ∀ n, Portion (b n) t)

lemma near_exists (cooling : BenchLimit r.F r.U b B) (s : r.Samples v t) :
    ∃ d, r.Near s d ∧ ((∀ n, s n ∈ (band (D n)).good) → PriceBounds B v d.1 d.2) := by
  cases v with
  | none =>
    obtain ⟨P, p, g⟩ := r.arch cooling (fun n => (s n).1) (fun n => (s n).2)
    exact ⟨(_, P), ⟨rfl, fun L x => p L x⟩,
      fun h => g fun n => ((D n).kind _).perks _ (h n)⟩
  | some v =>
    let : ∀ n, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue (r.F.K n) := fun n => coldNorm v (s n).1
    obtain ⟨P, p, g⟩ := r.frost cooling v (fun n => (s n).1) (fun n => (s n).2)
    exact ⟨(_, P), ⟨rfl, fun L x => p L x⟩,
      fun h => g fun n => ((D n).finiteAt v (s n).1).upper _ (h n)⟩

variable {L : r.Samples v t → Duo v t}

def watch (r : SweepEstimates) (f : C(Air v, ℝ)) (n : ℕ) :
    C(Drop (r.F.K n) v t, ℝ) :=
  ⟨fun x => f (r.lift x.1), continuous_sigma_iff.mpr fun τ => continuous_const (y := f (r.lift τ))⟩

lemma watches (near : ∀ s, r.Near s (L s)) (f : C(Air v, ℝ)) :
    Reads r.U L ⟨_, f.continuous.comp continuous_fst⟩ (r.watch f) := by
  intro s
  change Tendsto _ _ (𝓝 (f (L s).1))
  rw [(near s).fst]
  exact (f.continuous.tendsto _).comp (r.tendsto_lift _)

lemma separates (near : ∀ s, r.Near s (L s)) :
    Separates r.U L := by
  intro d e h
  by_contra! n
  refine h (duo_ext ?_ ?_)
  · by_contra z
    obtain ⟨f, l, r', -⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr z)
    have u : f d.1 = f e.1 := n _ _ (watches near f)
    rw [l rfl, r' rfl] at u
    exact zero_ne_one u
  · intro Y _ _ W x
    exact n ⟨_, continuous_trial x W⟩ _ fun s => (near s).price W x

lemma marginal (near : ∀ s, r.Near s (L s)) {μ} [IsFiniteMeasure μ]
    (tr : Tracks (fun n => band (D n)) r.U L μ) :
    μ.fst = sky qbar v := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [Measure.fst, integral_map measurable_fst.aemeasurable
    f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (tr _ _ (watches near f.toContinuousMap))
    ((r.average f.continuous).congr fun n => ?_)
  change _ = expt (D n) _
  rw [expt_eq, integral_sky]
  simp [watch]

def Mirrored : ∀ {v}, Measure (Duo v t) → Prop
  | none, μ => μ.map swapEmbeddings = μ
  | some _, _ => True

lemma mirrored (near : ∀ s, r.Near s (L s)) {μ} [IsFiniteMeasure μ]
    (tr : Tracks (fun n => band (D n)) r.U L μ) :
    Mirrored μ := by
  have inv := tr.invariant (separates near)
  cases v
  · exact inv swapEmbeddings (fun _ => echo)
      (fun n => echo_mean (D n)) fun s => (near _).unique (near s).flip
  · trivial

lemma limit_law (v : RPlace) (cooling : BenchLimit r.F r.U b B) :
    ∃ μ : Measure (Duo v t), IsProbabilityMeasure μ ∧ μ.fst = sky qbar v ∧
      μ.support ⊆ {d | PriceBounds B v d.1 d.2} ∧
      (∀ z, μ.map (move z) = μ) ∧ Mirrored μ ∧
      ∀ q : Probe v, Tendsto (fun n => q.stage r.F (D n)) r.U
        (𝓝 (∫ d, q.eval d ∂μ)) := by
  choose L near g using near_exists (v := v) D cooling
  obtain ⟨μ, p, tr, supp⟩ := vane _ r.U L (closed_perks B) g
  refine ⟨μ, p, marginal D near tr, supp, fun z => ?_, mirrored D near tr, fun q => ?_⟩
  · exact tr.invariant (separates near) (move z) (fun _ => slide z)
      (fun n => slide_mean (D n) z) fun s => (near _).unique ((near s).move z)
  · simp only [Probe.stage_eq]
    exact tr ⟨_, q.continuous_eval⟩ _ fun s => (near s).rate q

end SweepEstimates

/-! ### Passing to conditional laws

Patch gives an all-fibers disintegration with support control and
invariance. Then at infinity we average it with its mirror image,
preserving the joint support.
-/

namespace SweepEstimates

def Balanced : ∀ {v}, Kernel (Air v) (Warm v t) → Prop
  | none, κ => ∀ x, (κ x).map Thermal.conjugate = κ (mirror x)
  | some _, _ => True

namespace Balance

local notation "A" => Air none
local notation "c" => Thermal.conjugate
local notation "α" => sky qbar none

open TopologicalSpace

private local instance : SecondCountableTopology A :=
  (show ∀ u, SecondCountableTopology (Air u) from fun _ => inferInstance) none
private local instance : BorelSpace A :=
  (show ∀ u, BorelSpace (Air u) from fun _ => inferInstance) none
private local instance : T2Space A :=
  (show ∀ u, T2Space (Air u) from fun _ => inferInstance) none
private local instance : CompactSpace A :=
  (show ∀ u, CompactSpace (Air u) from fun _ => inferInstance) none

private lemma twice (x : A) : mirror (mirror x) = x :=
  RingHom.ext fun _ => star_star _

private lemma cc : Thermal.conjugate (t := t) ∘ c = id :=
  funext fun _ => Thermal.ext fun L x => by
    rw [Function.comp_apply, id_eq, Thermal.conjugate_ρ, Thermal.conjugate_ρ,
      show starRingEnd ℂ ∘ starRingEnd ℂ ∘ x = x from funext fun _ => star_star _]

private lemma cm : Measurable (Thermal.conjugate (t := t)) := Thermal.continuous_conjugate.measurable

private lemma dm : Measurable (swapEmbeddings (t := t)) := swapEmbeddings.continuous.measurable

variable (κ : Kernel A (Thermal t))

private def twin : Kernel A (Thermal t) := (κ.comap mirror sky_mirror.measurable).map c

private lemma twin_eq (x) : twin κ x = (κ (mirror x)).map c := Kernel.map_apply _ cm _

private def split : Kernel A (Thermal t) :=
  ⟨fun x => (2⁻¹ : ENNReal) • (κ + twin κ) x,
    Measure.measurable_of_measurable_coe _ fun _ h =>
      ((κ + twin κ).measurable_coe h).const_mul _⟩

private lemma split_eq (x) :
    split κ x = (2⁻¹ : ENNReal) • (κ x + twin κ x) := rfl

private lemma balance : Balanced (v := none) (split κ) := by
  intro x
  change (split κ x).map c = _
  rw [split_eq, split_eq, Measure.map_smul _ cm.aemeasurable, Measure.map_add _ _ cm, twin_eq, twin_eq,
    Measure.map_map cm cm, cc, Measure.map_id, twice, add_comm]

variable [IsMarkovKernel κ]

private instance : IsMarkovKernel (twin κ) :=
  Kernel.IsMarkovKernel.map _ cm

private instance : IsMarkovKernel (split κ) := by
  constructor
  intro x
  constructor
  rw [split_eq, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ,
    measure_univ, mul_add, mul_one, ENNReal.inv_two_add_inv_two]

variable {μ : Measure (Duo none t)}

private lemma same (j : α ⊗ₘ κ = μ) (m : μ.map swapEmbeddings = μ) :
    α ⊗ₘ split κ = μ := by
  have : SFinite α := (show ∀ v, SFinite (sky qbar v) from fun _ => inferInstance) none
  have g : α ⊗ₘ twin κ = μ := by
    rw [← m, ← j]
    ext s hs
    rw [Measure.map_apply dm hs, Measure.compProd_apply hs,
      Measure.compProd_apply (dm hs), ← sky_mirror.lintegral_comp
        (Kernel.measurable_kernel_prodMk_left hs)]
    congr 1
    funext x
    rw [twin_eq, twice, Measure.map_apply cm (measurable_prodMk_left hs)]
    rfl
  have a : α ⊗ₘ split κ = (2⁻¹ : ENNReal) • (α ⊗ₘ (κ + twin κ)) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.smul_apply, Measure.compProd_apply hs]
    exact lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)
  rw [a, Measure.compProd_add_right, j, g, smul_add, ← add_smul, ENNReal.inv_two_add_inv_two,
    one_smul]

omit [IsMarkovKernel κ] in
private lemma invariant (z : Plane) (h : ∀ x, (κ x).map (fun P => P.translate z) = κ x)
    (x) : (split κ x).map (fun P => P.translate z) = split κ x := by
  have s : Measurable (fun P : Thermal t => P.translate z) :=
    (Warm.continuous_translate (v := none) (t := t) z).measurable
  rw [split_eq, twin_eq, Measure.map_smul _ s.aemeasurable, Measure.map_add _ _ s, h, Measure.map_map s cm]
  have e := (Measure.map_map (μ:=κ (mirror x)) cm s)
  rw [h] at e
  exact congrArg (fun m => (2⁻¹ : ENNReal) • (κ x + m)) e.symm

omit [IsMarkovKernel κ] in
private lemma supported (m : μ.map swapEmbeddings = μ)
    (h : ∀ x y, y ∈ (κ x).support → (x, y) ∈ μ.support) (x y)
    (hy : y ∈ (split κ x).support) : (x, y) ∈ μ.support := by
  have le : split κ x ≤ κ x + twin κ x := by
    rw [split_eq]
    refine Measure.le_iff.mpr fun _ _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr one_le_two)
  have s := Measure.support_mono le hy
  rw [Measure.support_add, twin_eq] at s
  rcases s with s|s
  · exact h x y s
  rw [support_map _ Thermal.continuous_conjugate] at s
  obtain ⟨P, hP, rfl⟩ := s
  rw [← m, support_map μ swapEmbeddings.continuous]
  exact ⟨(mirror x, P), h _ _ hP, Prod.ext (twice x) rfl⟩

end Balance

open Balance

lemma patch {μ : Measure (Duo v t)} [IsProbabilityMeasure μ] {B : ConicProfile qbar}
    (fst : μ.fst = sky qbar v) (supp : μ.support ⊆ {d | PriceBounds B v d.1 d.2})
    (inv : ∀ z, μ.map (move z) = μ)
    (mirror : Mirrored μ) :
    ∃ κ : Kernel (Air v) (Warm v t), IsMarkovKernel κ ∧
      sky qbar v ⊗ₘ κ = μ ∧ Balanced κ ∧
      (∀ x y, y ∈ (κ x).support → (x, y) ∈ μ.support) ∧
      ∀ x, Kind B v t x (κ x) := by
  obtain ⟨κ, p, j, h, g⟩ := Patch.patch μ (fun x => fst.symm ▸ full v x)
    (fun z => Warm.continuous_translate z) inv
  rw [fst] at j
  cases v
  · exact ⟨split κ, inferInstance, same κ j mirror, balance κ, supported κ mirror h, fun x =>
      ⟨fun z => invariant κ z (g z) x, fun y hy => supp (supported κ mirror h x y hy)⟩⟩
  · exact ⟨κ, p, j, trivial, h, fun x => ⟨fun z => g z x, fun y hy => supp (h x y hy)⟩⟩

public theorem gleam {r : SweepEstimates} {b : ∀ n, ConicProfile (r.F.K n)} {B : ConicProfile qbar}
    (D : ∀ n, Portion (b n) t) (cooling : BenchLimit r.F r.U b B) :
    ∃ S : Sheet B Set.univ t,
      (∀ v x y, y ∈ (S.law v trivial x).support → (x, y) ∈ (S.joint v trivial).support) ∧
      ∀ v (q : Probe v), Tendsto (fun n => q.stage r.F (D n)) r.U (𝓝 (q.cloud S)) := by
  choose μ p f g i m l using fun v => limit_law D v cooling
  choose κ prob j mir s h using fun v => patch (f v) (g v) (i v) (m v)
  let S : Sheet B Set.univ t := {
    arch := trivial
    law v _ := κ v
    markov v _ := prob v
    kind v _ := h v
    mirror := mir none }
  refine ⟨S, fun v x y hy => ?_, fun v q => ?_⟩
  · rw [show S.joint v trivial = _ from j v]
    exact s v x y hy
  · rw [Probe.cloud, show S.joint v trivial = _ from j v]
    exact l v q

public theorem sheet {r : SweepEstimates} {b : ∀ n, ConicProfile (r.F.K n)} {B : ConicProfile qbar}
    (D : ∀ n, Portion (b n) t) (cooling : BenchLimit r.F r.U b B) :
    ∃ S : Sheet B Set.univ t,
      ∀ v (q : Probe v), Tendsto (fun n => q.stage r.F (D n)) r.U (𝓝 (q.cloud S)) := by
  obtain ⟨S, _, h⟩ := gleam D cooling
  exact ⟨S, h⟩

end SweepEstimates

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
