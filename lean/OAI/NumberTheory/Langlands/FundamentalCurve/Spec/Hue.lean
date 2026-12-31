module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Call
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge.GaugeRec
import OAI.NumberTheory.Langlands.MeterScore
import OAI.NumberTheory.Langlands.Meter.Pull

/-!
# Gauged cost profile

In a model, form the joint meter of column tuple and latent cost profile.
If column tuples span, shown generated (on top of column-tuple cells)
by the strict-threshold cells. `Hue` organizes displacement-independent
data, suitable for descending without the whole model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac Topology

attribute [local instance] rankCC heightInner

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} [R.Full] {P : R.B} {s : Scalar R}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V]
  {r : Label (P ⊗ₒ P) (Rotation V)} {u : Label P (Rotation V)}
  {F : Test P d V} {B : Test P d' V}
  {e : V →L[ℝ] s.H}

open Gauge
open scoped RankMetric

local instance costMeasurable {W : Type} [TopologicalSpace W] :
    MeasurableSpace C(W, ℝ) := borel _

local instance costBorel {W : Type} [TopologicalSpace W] :
    BorelSpace C(W, ℝ) := ⟨rfl⟩

omit [Division] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem rotationAction : Action (fun (g : Rotation V) (x : V) => g x) where
  continuous := (Rotation.continuous_clm.comp continuous_fst).clm_apply continuous_snd
  one _ := rfl
  mul _ _ _ := rfl

abbrev canvas (d V : Type) [TopologicalSpace V] := (d → V) × C(V, ℝ)

def rate (q : ℚ) (x : d → ℤ) (a : canvas d V) :=
  (q : ℝ) * a.2 (rowEval a.1 (mark x))

omit [Division] in
theorem measurable_rate (q : ℚ) (x : d → ℤ) :
    Measurable (rate (V := V) q x) :=
  measurable_const.mul (measurable_observe
    (continuous_rowEval continuous_id continuous_const).measurable)

def line (q : ℚ) (x : d → ℤ) (t : ℝ) : Set (canvas d V) :=
  {a | t < rate q x a}

omit [Division] in
theorem measurableSet_line (q : ℚ) (x : d → ℤ) (t : ℝ) :
    MeasurableSet (line (V := V) q x t) :=
  measurableSet_lt measurable_const (measurable_rate _ _)

section

variable {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]

def Exposes (p : Set L) (n : Meter L (canvas d V)) :=
  ∀ x, x ≠ 0 → ∀ q, q = -2 ∨ q = 2 →
    Dense {t | n.cell (line q x t) ∈ p}

def Generated [MetricSpace L] (n : Meter L (canvas d V)) :=
  ∀ p, Gauge.Part p → Cells p n.fst → Exposes p n → Cells p n

end

abbrev Chart (F : Test P d V) := Meter (BaseCuts F) (canvas d V)

structure Hue (F : Test P d V) (n : Chart F) : Prop where
  first : n.fst = F.m
  gt (q x) (i : Mask F.full (theta q x)) (t) : i.gt t = n.cell (line q x t)
  generated : Generated n

def Spans (F : Test P d V) : Prop :=
  ∀ᵐ y ∂F.m.law, Submodule.span ℝ (range y) = ⊤

section

omit [Division]

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
  {p : Set L}

private theorem fill (F : Score L) (hp : IsClosed p)
    (hd : Dense {t | F.gt t ∈ p}) (t : ℝ) : F.ge t ∈ p ∧ F.gt t ∈ p := by
  have h {s} (hs : IsOpen s) (h : t ∈ closure s) :
      ∃ᶠ u in 𝓝[s] t, F.gt u ∈ p := by
    change ∃ᶠ u in 𝓝[s] t, u ∈ {u | F.gt u ∈ p}
    rw [frequently_mem_iff_neBot, nhdsWithin, inf_assoc,
      inf_principal, ← nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot]
    exact closure_minimal (hd.open_subset_closure_inter hs) isClosed_closure h
  exact ⟨hp.mem_of_frequently_of_tendsto (h isOpen_Iio (by simp)) (F.tendsto_gt_left t),
    hp.mem_of_frequently_of_tendsto (h isOpen_Ioi (by simp)) (F.tendsto_gt_right t)⟩

theorem Exposes.rate_cells {n : Meter L (canvas d V)}
    (h : Exposes p n) (hp : Gauge.Part p) {x} (hx : x ≠ 0) :
    Cells p (n.map _ (measurable_rate 2 x)) := by
  have hd {q} (hq : q = -2 ∨ q = 2) :
      Dense {t | (n.map _ (measurable_rate q x)).score.gt t ∈ p} := by
    simp_rw [Meter.gt_score, Meter.cell_map _ measurableSet_Ioi]
    exact h x hx q hq
  apply hp.cells_real
  · intro t
    rw [← Meter.ge_score]
    exact (fill _ hp.closed (hd (.inr rfl)) t).1
  · intro t
    have k := (fill _ hp.closed (hd (.inl rfl)) (-t)).2
    rw [Meter.gt_score, Meter.cell_map _ measurableSet_Ioi] at k
    rw [Meter.cell_map _ measurableSet_Iio, show rate 2 x ⁻¹' Iio t =
      rate (-2) x ⁻¹' Ioi (-t) from by ext; simp [rate]]
    exact k

end

def tariff (e : V →L[ℝ] s.H) : C(V, ℝ) := ⟨fun x => ‖e x‖ ^ 2, by fun_prop⟩

def dye (e : V →L[ℝ] s.H) (a : Swatch d V) : canvas d V :=
  (a.1, rotationAction.onCost a.2 (tariff e))

omit [Fintype d] [R.Full] [BorelSpace V] in
theorem measurable_dye (e : V →L[ℝ] s.H) :
    Measurable (dye (d := d) e) :=
  measurable_fst.prodMk (rotationAction.costAction.continuous.measurable.comp
    (measurable_snd.prodMk measurable_const))

def palette (e : V →L[ℝ] s.H) (u : Label P (Rotation V)) (F : Test P d V) : Chart F :=
  (F.color u).map _ (measurable_dye e)

omit [R.Full] [BorelSpace V] in
theorem read_palette : (F.color u).Read (palette e u F) (dye e) :=
  ⟨measurable_dye _, rfl⟩

theorem Model.hue [Division.Laws] [PencilExtension.{0}] [Concentration]
    (m : Model s u F e) (K : Setting s r u) (h : F.Valid s r) (hs : Spans F) :
    Hue F (palette e u F) := by
  let n := palette e u F
  have hn : (F.color u).Read n (dye e) := read_palette
  have hf := hn.fst.eq (K.read_left h) (.of_forall fun _ => rfl)
  refine ⟨hf, fun q x i t => ?_, ?_⟩
  · rw [m.gt, hn.cell_eq (measurableSet_line q x t)]
    rfl
  intro p hp hy hd
  let v := fun j (y : d → V) => rowEval y (probe j)
  have hv (j) : Measurable (v j) := (continuous_rowEval continuous_id continuous_const).measurable
  apply hp.cells_score hy hv
  · rw [hf, ← Meter.ae_law]
    exact hs.mono fun y h => (rowEval_surjective h).denseRange.comp denseRange_probe
      (continuous_rowEval continuous_const continuous_id)
  rintro ⟨x,k⟩
  have ht := hn.map _ (measurable_observe (hv (x,k)))
  by_cases hx : x = 0
  · subst x
    rw [ht.eq (hn.fst.map (fun _ => 0) measurable_const) ?_]
    · exact hy.read (Meter.read_map _ _ _)
    · apply Eventually.of_forall
      intro a
      change ‖e (sample a (probe (0,k)))‖ ^ 2 = 0
      have z : probe ((0 : d → ℤ),k) = 0 := by ext; simp [probe]
      simp [z]
  let f := fun t : ℝ => (k : ℝ)⁻¹ ^ 2 * (t / 2)
  have hr := hn.map _ (measurable_rate 2 x)

  rw [ht.eq (hr.map f (by unfold f; fun_prop)) ?_]
  · exact (hd.rate_cells hp hx).read (Meter.read_map _ _ _)
  · apply Eventually.of_forall
    intro a
    change ‖e (sample a ((k : ℝ)⁻¹ • mark x))‖ ^ 2 =
      f (((2 : ℚ) : ℝ) * ‖e (sample a (mark x))‖ ^ 2)
    rw [map_smul, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    unfold f; push_cast; ring

section

omit [Division] [FiniteDimensional ℝ V] [BorelSpace V]

variable {L M : Type} [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L]
  [Lattice M] [BoundedOrder M] [Ranked M] [MetricSpace M] [RankMetric M]
  {n : Meter L (canvas d V)}

theorem Generated.push (h : Generated n) (f : RankHom L M) : Generated (n.push f) := by
  intro p hp hy he
  rw [Meter.fst_push] at hy
  exact h _ (hp.preimage f) hy he

theorem Generated.of_push [RankCC L] {f : RankHom L M}
    (h : Generated (n.push f)) (hf : f.scale = 1) : Generated n := by
  intro p hp hy he
  have h' : Cells (f '' p) (n.push f) := by
    apply h _ (hp.image hf)
    · rw [Meter.fst_push]
      exact fun E => mem_image_of_mem f (hy E)
    · intro x hx q hq
      exact (he x hx q hq).mono fun _ hk => mem_image_of_mem f hk
  intro E
  obtain ⟨a,ha,eq⟩ := h' E
  have k : a = n.cell E := f.injective (by simp [hf]) eq
  exact k ▸ ha

end

def HasMasks (F : Test P d V) :=
  ∀ x, x ≠ 0 → ∀ q, q = -2 ∨ q = 2 → Nonempty (Mask F.full (theta q x))

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem Hue.recover {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]
    [MetricSpace L] [RankMetric L] (h : HasMasks F)
    {f : RankHom (BaseCuts F) L} (hf : f.scale = 1)
    {n : Meter L (canvas d V)} (hn : Generated n)
    (hy : n.fst = F.m.push f)
    (he : ∀ q x (i : Mask F.full (theta q x)) t, f (i.gt t) = n.cell (line q x t)) :
    ∃ m : Chart F, Hue F m ∧ m.push f = n := by
  have hp : Gauge.Part (range f) := by simpa using part_univ.image hf
  have hk : Cells (range f) n := by
    apply hn _ hp
    · rw [hy]; exact fun E => ⟨F.m.cell E, rfl⟩
    · intro x hx q hq
      obtain ⟨i⟩ := h x hx q hq
      exact dense_univ.mono fun t _ => ⟨_, he q x i t⟩
  have hf' : 0 < f.scale := by simp [hf]
  obtain ⟨m,rfl⟩ := Meter.exists_push (m := n) hf' (fun E _ => hk E)
  rw [Meter.fst_push] at hy
  exact ⟨m, ⟨Meter.push_injective hf' hy, fun q x i t => f.injective hf' (he q x i t),
    hn.of_push hf⟩, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
