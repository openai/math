module
public import OAI.Yamabe.Manifolds.Lie.Exponential
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Monopole.SpinorGauge
public import OAI.Yamabe.Boundary.TraceComposition
public import OAI.Yamabe.Boundary.TraceRegular
public import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.MatrixRepresentations
import OAI.Yamabe.Manifolds.MatrixTube

namespace OAI

/-!
# Boundary gauge group

We use Sobolev gauge transformations on the boundary torus at trace regularity
`H^(m-1/2)`, in a trivialization. This group contains actual maps for pointwise
formulas. Smoothness of operations, exponential and logarithm reduces to
Nemytskii estimates. We avoid local patching by using a global matrix embedding
of the fiber and a tubular-neighborhood retract.
-/

@[expose] public section
noncomputable section

open Yamabe Manifolds Monopole Sobolev Boundary
open Filter Set Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Gauge

local notation "T" => UnitAddTorus (Fin 3)
local notation "M" => Spinor →L[ℝ] Spinor

abbrev GaugeTrace.rep (g : GaugeGroup) : M := (Spinor.gauge g).toContinuousLinearMap

/-- Boundary gauge transformations at `H^(m-1/2)`. Use at high `m`. -/
structure GaugeTrace (m : ℕ) where
  toFun : T → GaugeGroup
  isTrace : IsTrace m (fun y => GaugeTrace.rep (toFun y))

namespace GaugeTrace

variable {m : ℕ}

instance : CoeFun (GaugeTrace m) (fun _ => T → GaugeGroup) := ⟨toFun⟩

@[ext]
lemma ext {g h : GaugeTrace m} (e : ∀ y, g y = h y) : g = h := by
  cases g
  cases h
  congr
  exact funext e

/-- Regard as a matrix-valued trace map. -/
def matrix (g : GaugeTrace m) : Trace m M := Trace.pack m (fun y => rep (g y))

instance : TopologicalSpace (GaugeTrace m) := .induced matrix inferInstance

lemma isInducing_mat : IsInducing (matrix (m := m)) := ⟨rfl⟩

instance : Space (GaugeTrace m) := Space.induced matrix isInducing_mat.continuous

instance : Unparameterized (GaugeTrace m) := ⟨fun _ _ => rfl⟩

variable {P : Type*} [TopologicalSpace P] [Space P]
variable {n : ℕ∞}

lemma smoothWithin_iff {f : P → GaugeTrace m} {s : Set P} {p : P} :
    SmoothWithin n f s p ↔ SmoothWithin n (fun q => (f q).matrix) s p :=
  smoothWithin_induced_iff isInducing_mat

lemma smoothAt_iff {f : P → GaugeTrace m} {p : P} :
    SmoothAt n f p ↔ SmoothAt n (fun q => (f q).matrix) p :=
  smoothWithin_iff

lemma smooth_iff {f : P → GaugeTrace m} :
    Smooth n f ↔ Smooth n (fun q => (f q).matrix) :=
  forall_congr' fun _ => smoothAt_iff

lemma smooth_mat : Smooth ⊤ (matrix (m := m)) := (smooth_iff (f := id)).mp smooth_id

lemma smooth_rep : Smooth ⊤ rep :=
  smooth_cle_iff.mp Spinor.gauge.smooth

lemma exists_retract : ∃ r : (M) → GaugeGroup, ∀ g,
    r (rep g) = g ∧ SmoothAt ⊤ r (rep g) := by
  let t := MatrixTube.ofInjective (Spinor.gauge.toOrthogonal Spinor.norm_gauge)
    (Spinor.gauge.injective_toOrthogonal _ Spinor.gauge_injective)
  exact ⟨t.proj, fun g => ⟨t.left_inv g, t.smooth (t.matrix_mem g)⟩⟩

/-- Retraction from matrices, smooth near gauge matrices. -/
def retract : (M) → GaugeGroup :=
  exists_retract.choose

lemma retract_rep (g : GaugeGroup) : retract (rep g) = g :=
  (exists_retract.choose_spec g).1

lemma smoothAt_retract (g : GaugeGroup) : SmoothAt ⊤ retract (rep g) :=
  (exists_retract.choose_spec g).2

variable [HighOrder m]

lemma eval_mat (g : GaugeTrace m) (y : T) : g.matrix.eval y = rep (g y) :=
  congrFun (IsTrace.eval_pack g.isTrace) y

lemma retract_mat (g : GaugeTrace m) (y : T) : retract (g.matrix.eval y) = g y := by
  rw [eval_mat, retract_rep]

lemma smoothAt_retract_mat (g : GaugeTrace m) (y : T) : SmoothAt ⊤ retract (g.matrix.eval y) := by
  rw [eval_mat]; exact smoothAt_retract _

lemma isEmbedding_mat : IsEmbedding (matrix (m := m)) := by
  refine ⟨isInducing_mat, fun g h eq => ext fun y => ?_⟩
  rw [← retract_mat, eq, retract_mat]

lemma mat_injective : Function.Injective (matrix (m := m)) :=
  isEmbedding_mat.injective

instance : T2Space (GaugeTrace m) := isEmbedding_mat.t2Space

lemma smoothWithin_plot_iff {f : P → GaugeTrace m} {s : Set P} {p : P} :
    SmoothWithin n f s p ↔ TraceFamilyWithin n m (fun q y => rep (f q y)) s p := by
  simp_rw [← eval_mat, traceFamilyWithin_eval_iff]
  exact smoothWithin_iff

lemma smoothAt_plot_iff {f : P → GaugeTrace m} {p : P} :
    SmoothAt n f p ↔ TraceFamilyAt n m (fun q y => rep (f q y)) p :=
  smoothWithin_plot_iff

/-- Include smooth gauges. -/
def ofSmooth (m : ℕ) [HighOrder m] (g : T → GaugeGroup) (hg : Smooth ⊤ g) : GaugeTrace m where
  toFun := g
  isTrace := .of_smooth (smooth_rep.comp hg)

instance : One (GaugeTrace m) := ⟨ofSmooth m (fun _ => 1) smooth_const⟩

@[simp]
lemma one_apply (y : T) : (1 : GaugeTrace m) y = 1 := rfl

open Classical in
def pack (m : ℕ) [HighOrder m] (g : T → GaugeGroup) : GaugeTrace m :=
  if hg : IsTrace m (fun y => rep (g y)) then ⟨g, hg⟩ else 1

lemma pack_apply {g : T → GaugeGroup} (hg : IsTrace m (fun y => rep (g y))) (y : T) :
    pack m g y = g y := by
  rw [pack, dite_eq_left hg]

variable {P' : Type} [TopologicalSpace P'] [Space P']

lemma smooth_of_uncurry {f : P' → GaugeTrace m}
    (hf : Smooth ⊤ (fun z : P' × T => f z.1 z.2)) : Smooth ⊤ f := by
  intro p
  rw [smoothAt_plot_iff]
  apply TraceFamilyWithin.of_joint
  exact fun y => (smooth_rep.comp hf).smoothWithin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma plotA_comp {f : P' → T → E} {p : P'} (hf : TraceFamilyAt n m f p)
    {φ : E → F} (hφ : ∀ y, SmoothAt ⊤ φ (f p y)) :
    TraceFamilyAt n m (fun q y => φ (f q y)) p :=
  hf.post (g := fun z => φ z.2.2) (fun y => (hφ y).comp_of_eq smoothAt_id.snd.snd rfl)

lemma plotA_map (φ : GaugeGroup → E) (g : GaugeTrace m)
    (hφ : ∀ y, SmoothAt ⊤ φ (g y)) :
    TraceFamilyAt ⊤ m (fun h : GaugeTrace m => fun y => φ (h y)) g := by
  simp_rw [← retract_mat]
  refine plotA_comp (traceFamilyWithin_eval (smooth_mat g)) (φ := fun z => φ (retract z)) ?_
  intro y
  exact (hφ y).comp_of_eq (smoothAt_retract_mat g y) (retract_mat g y)

lemma exists_postcomp (m : ℕ) [HighOrder m] (φ : GaugeGroup → E) (hφ : Smooth ⊤ φ) :
    ∃ f : GaugeTrace m → Trace m E, Smooth ⊤ f ∧ ∀ g y, (f g).eval y = φ (g y) := by
  have h (g : GaugeTrace m) := plotA_map φ g (fun _ => hφ _)
  exact ⟨_, fun g => (h g).pack, fun g y => congrFun (IsTrace.eval_pack (h g).isTrace) y⟩

/-! ## Group -/

lemma plotA_mul (p : GaugeTrace m × GaugeTrace m) :
    TraceFamilyAt ⊤ m (fun q : GaugeTrace m × GaugeTrace m =>
      fun y => rep (q.1 y * q.2 y)) p := by
  simp_rw [← retract_mat]
  refine plotA_comp (TraceFamilyWithin.prodMk (traceFamilyWithin_eval ((smooth_mat.comp smooth_id.fst) p))
    (traceFamilyWithin_eval ((smooth_mat.comp smooth_id.snd) p)))
    (φ := fun z => rep (retract z.1 * retract z.2)) ?_
  intro y
  exact (smooth_rep _).comp (SmoothAt.gmul ((p.1.smoothAt_retract_mat y).comp_of_eq smoothAt_id.fst rfl)
    ((p.2.smoothAt_retract_mat y).comp_of_eq smoothAt_id.snd rfl))

lemma plotA_inv (g : GaugeTrace m) :
    TraceFamilyAt ⊤ m (fun h : GaugeTrace m => fun y => rep ((h y)⁻¹)) g :=
  plotA_map (fun z => rep (z⁻¹)) g (fun _ => smooth_rep.comp smooth_id.ginv _)

instance : Group (GaugeTrace m) where
  mul g h := ⟨fun y => g y * h y, (plotA_mul (g, h)).isTrace⟩
  inv g := ⟨fun y => (g y)⁻¹, (plotA_inv g).isTrace⟩
  mul_assoc a b c := ext fun y => mul_assoc (a y) (b y) (c y)
  one_mul g := ext fun y => one_mul (g y)
  mul_one g := ext fun y => mul_one (g y)
  inv_mul_cancel g := ext fun y => inv_mul_cancel (g y)

@[simp]
lemma mul_apply (g h : GaugeTrace m) (y : T) : (g * h) y = g y * h y := rfl

@[simp]
lemma inv_apply (g : GaugeTrace m) (y : T) : g⁻¹ y = (g y)⁻¹ := rfl

instance : SmoothGroup (GaugeTrace m) where
  smooth_mul p := smoothAt_plot_iff.mpr (plotA_mul p)
  smooth_inv p := smoothAt_plot_iff.mpr (plotA_inv p)

/-! ## Evaluation -/

def groupEvaluation (m : ℕ) [HighOrder m] (y : T) : GaugeTrace m →G GaugeGroup where
  toFun g := g y
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := by
    simp_rw [← retract_mat]
    intro g
    refine (smoothAt_retract_mat g y).comp_of_eq ?_ rfl
    simp_rw [← Trace.evalL_apply]
    exact (smooth_mat g).clm _

lemma smooth_apply {k : ℕ} (hk : k + 2 < m) :
    Smooth k (fun z : GaugeTrace m × T => z.1 z.2) := by
  simp_rw [← retract_mat]
  exact fun z => ((smoothAt_retract_mat z.1 z.2).of_le le_top).comp_of_eq
    ((Trace.smooth_eval_joint hk).comp
      (((smooth_mat.comp smooth_id.fst).of_le le_top).prodMk smooth_id.snd) z) rfl

lemma sm (g : GaugeTrace m) (k : ℕ) (hk : k + 2 < m) : Smooth k g :=
  (smooth_apply hk).comp ((smooth_const (y := g)).prodMk smooth_id)

lemma smooth_one (g : GaugeTrace m) : Smooth 1 g := by
  simpa only [Nat.cast_one] using g.sm 1 (by have := high_order m; omega)

lemma continuous (g : GaugeTrace m) : Continuous g := g.smooth_one.continuous

lemma continuous_apply : Continuous (fun z : GaugeTrace m × T => z.1 z.2) :=
  (smooth_apply (k := 0) (by have := high_order m; omega)).continuous

def toprodComplex (g : GaugeTrace m) : C(T, GaugeGroup) := ⟨g, g.continuous⟩

/-! ## Lie group -/

lemma plotA_exp (x : Trace m GaugeAlgebra) :
    TraceFamilyAt ⊤ m (fun z : Trace m GaugeAlgebra => fun y => rep (Lie.exp GaugeGroup (z.eval y))) x :=
  plotA_comp (traceFamilyWithin_eval smoothAt_id) (φ := rep ∘ Lie.exp GaugeGroup)
    (fun _ => smooth_rep.comp (Lie.smooth_exp GaugeGroup) _)

lemma plotA_log : TraceFamilyAt ⊤ m (fun g : GaugeTrace m => fun y => Lie.log GaugeGroup (g y)) 1 :=
  plotA_map _ _ (fun _ => Lie.smoothAt_log GaugeGroup)

def localLog (g : GaugeTrace m) : Trace m GaugeAlgebra :=
  Trace.pack m (fun y => Lie.log GaugeGroup (g y))

lemma ee_localLog :
    ∀ᶠ g : GaugeTrace m in 𝓝 1, ∀ y, (localLog g).eval y = Lie.log GaugeGroup (g y) := by
  simpa only [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] using
    (plotA_log (m := m)).eventually_isTrace.mono fun g hg =>
      show ∀ y, (localLog g).eval y = Lie.log GaugeGroup (g y) from congrFun hg.eval_pack

lemma ee_all {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace Z]
    {f : X × Y → Z} (hf : Continuous f) {x : X} {p : Z → Prop}
    (h : ∀ y, ∀ᶠ z in 𝓝 (f (x, y)), p z) :
    ∀ᶠ w in 𝓝 x, ∀ y, p (f (w, y)) := by
  have hs : {x} ×ˢ (univ : Set Y) ⊆ f ⁻¹' interior {z | p z} := by
    rintro ⟨_, y⟩ ⟨rfl : _ = _, -⟩
    exact mem_interior_iff_mem_nhds.mpr (h y)
  obtain ⟨u, v, hu, _, hx, hy, huv⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (isOpen_interior.preimage hf) hs
  filter_upwards [hu.mem_nhds (hx rfl)] with w hw y
  exact interior_subset (huv (a := (w,y)) ⟨hw, hy trivial⟩)

lemma continuous_eval_joint :
    Continuous (fun z : Trace m E × T => z.1.eval z.2) :=
  (Trace.smooth_eval_joint (k := 0) (by have := high_order m; omega)).continuous

@[reducible] instance : LieGroup (GaugeTrace m) := LieGroup.of {
  toUnparameterized := inferInstance
  toSmoothGroup := inferInstance
  Lie := Trace m GaugeAlgebra
  exp x := ⟨fun y => Lie.exp GaugeGroup (x.eval y), (plotA_exp x).isTrace⟩
  log := localLog
  smooth_exp x := smoothAt_plot_iff.mpr (plotA_exp x)
  smoothAt_log := plotA_log.pack
  exp_log_eventually := by
    have he : ∀ᶠ g : GaugeTrace m in 𝓝 1, ∀ y, Lie.exp GaugeGroup (Lie.log GaugeGroup (g y)) = g y :=
      ee_all continuous_apply (p := fun z => Lie.exp GaugeGroup (Lie.log GaugeGroup z) = z)
        (fun _ => Lie.exp_log_ee GaugeGroup)
    filter_upwards [ee_localLog, he] with g hg h
    apply ext
    intro y
    change Lie.exp GaugeGroup ((localLog g).eval y) = g y
    rw [hg, h]
  log_exp_eventually := by
    have he : ∀ᶠ x : Trace m GaugeAlgebra in 𝓝 0, ∀ y,
        Lie.log GaugeGroup (Lie.exp GaugeGroup (x.eval y)) = x.eval y :=
      ee_all continuous_eval_joint
        (p := fun z => Lie.log GaugeGroup (Lie.exp GaugeGroup z) = z) (fun y => by
          rw [Trace.eval_zero_hi]
          exact Lie.log_exp_ee GaugeGroup)
    filter_upwards [he] with x hx
    change Trace.pack m (fun y => Lie.log GaugeGroup (Lie.exp GaugeGroup (x.eval y))) = x
    rw [funext hx, Trace.pack_eval]
  exp_add_smul s t x := ext fun y => by
    change Lie.exp GaugeGroup _ = Lie.exp GaugeGroup _ * Lie.exp GaugeGroup _
    rw [Trace.eval_smul_hi, Trace.eval_smul_hi, Trace.eval_smul_hi]
    exact Lie.exp_add_smul GaugeGroup s t (x.eval y)
}

lemma exp_apply (x : Trace m GaugeAlgebra) (y : T) :
    Lie.exp (GaugeTrace m) x y = Lie.exp GaugeGroup (x.eval y) := rfl

lemma evalG_dLie (m : ℕ) [HighOrder m] (y : T) :
    (groupEvaluation m y).dLie = Trace.evalL y :=
  SmoothGroupHom.dLie_unique _ _ fun _ => by rw [Trace.evalL_apply]; rfl

lemma evalG_dLie_apply (y : T) (x : Trace m GaugeAlgebra) :
    (groupEvaluation m y).dLie x = x.eval y := by
  rw [evalG_dLie, Trace.evalL_apply]

/-! ## Density -/

/-- Smooth gauges are dense in the trace boundary group. Approximate in the ambient
trace space, then project back by the pointwise tubular neighborhood retract. -/
theorem dense_smooth (m : ℕ) [HighOrder m] :
    Dense {g : GaugeTrace m | Smooth ⊤ g} := by
  intro g
  let A (x : Trace m M) := Trace.pack m (fun y => rep (retract (x.eval y)))
  have ha : ContinuousAt A g.matrix := by
    have hp : TraceFamilyAt ⊤ m (fun x : Trace m M => fun y =>
        rep (retract (x.eval y))) g.matrix :=
      plotA_comp (traceFamilyWithin_eval smoothAt_id) (φ := rep ∘ retract)
        (fun y => (smooth_rep _).comp (g.smoothAt_retract_mat y))
    exact SmoothAt.continuousAt hp.pack
  have hag : A g.matrix = g.matrix := by
    dsimp only [A]
    simp_rw [retract_mat]
    rfl
  have he : ∀ᶠ x : Trace m M in 𝓝 g.matrix, ∀ y, SmoothAt ⊤ retract (x.eval y) :=
    ee_all continuous_eval_joint (p := SmoothAt ⊤ retract)
      (fun y => (g.smoothAt_retract_mat y).eventually)
  have hf : ∃ᶠ x : Trace m M in 𝓝 g.matrix, Smooth ⊤ x.eval :=
    mem_closure_iff_frequently.mp (Trace.dense_smooth _)
  rw [isInducing_mat.closure_eq_preimage_closure_image, mem_preimage,
    ← hag, mem_closure_iff_frequently]
  apply ha.tendsto.frequently
  refine (hf.and_eventually he).mono ?_
  rintro x ⟨h1, h2⟩
  have hs : Smooth ⊤ (fun y => retract (x.eval y)) := fun y => (h2 y).comp (h1 y)
  exact ⟨ofSmooth m _ hs, hs, rfl⟩

end GaugeTrace
end Yamabe.Gauge

end

end

end OAI
