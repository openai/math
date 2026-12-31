module

public import OAI.Combinatorics.Langlands.UpperCodes.GridCode
import OAI.NumberTheory.Langlands.Grid.GridGen
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.MeasureTheory.Measure.Prokhorov
import OAI.NumberTheory.Langlands.GridFinite

/-!
# The criterion for joining measured grids

P1, calculus:grid (part). Code each margin into a Cantor cube.
There we take finite-bit joints, followed by a compactness argument on
their laws and extension from clopen generators. Finally pull back.
-/

/-! ## Uniqueness and pullback -/

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.Grid

open MeasureTheory Set

variable {Ω Θ : Type*}
  [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [PartialOrder Θ] [MeasurableSpace Θ] [StandardBorelSpace Θ]
  {L : Type*} [CompleteLattice L] [Ranked L]

/-- A grid on a standard Borel space is determined on any countable family of upper
events reflecting the order. -/
public theorem ext_tests [CutOK L] {G H : Grid Ω L} {ι : Type*} [Countable ι]
    (f : ι → Set Ω) (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    (eq : ∀ i, G.cut (f i) = H.cut (f i)) :
    G = H := by
  have pe (p : Expr ι) : G.cut (p.eval f) = H.cut (p.eval f) := by
    rw [G.cut_eval hf, H.cut_eval hf, funext eq]
  have law : G.law = H.law := by
    apply measure_ext_eval hf hr
    intro p
    rw [← G.rk_cut (p.upperEvent hf), ← H.rk_cut (p.upperEvent hf), pe]
  refine ext _ _ law ?_
  intro s hs
  rw [← rdist_eq_zero]
  refine le_antisymm (le_of_forall_pos_lt_add ?_) (rdist_nonneg ..)
  intro ε hε
  obtain ⟨p, hp⟩ := exists_expr hf hr G.law hs (half_pos hε)
  refine (rdist_triangle _ (G.cut (p.eval f)) _).trans_lt ?_
  rw [G.rdist_cut hs (p.upperEvent hf), pe, rdist_comm, H.rdist_cut hs (p.upperEvent hf),
    ← law, zero_add]
  simpa only [add_halves] using add_lt_add hp hp

variable [CutOK L] [UpperCodes Θ]

omit [StandardBorelSpace Θ] in
public theorem map_injective_of_embedding (e : Ω ↪o Θ) (he : Measurable e) :
    Function.Injective (fun G : Grid Ω L => G.map e he e.monotone) := by
  intro G H h
  obtain ⟨f, hf, hr⟩ := UpperCodes.exists_tests (Ω := Θ)
  refine ext_tests _ (fun i => (hf i).preimage he e.monotone)
    (fun _ _ hxy => e.le_iff_le.mp (hr _ _ hxy)) ?_
  intro i
  dsimp only at h
  rw [← G.cut_map _ he e.monotone (hf i), ← H.cut_map _ he e.monotone (hf i), h]

/-- Pull back a grid along an order embedding when its law is supported on the image. -/
public theorem exists_pullback (G : Grid Θ L) (e : Ω ↪o Θ) (he : Measurable e)
    (ha : ∀ᵐ y ∂G.law, y ∈ range e) :
    ∃ H : Grid Ω L, H.map e he e.monotone = G := by
  have he' := he.measurableEmbedding e.injective
  let μ := G.law.comap e
  have map : μ.map e = G.law :=
    (he'.map_comap G.law).trans (Measure.restrict_eq_self_of_ae_mem ha)
  have : IsFiniteMeasure μ :=
    ⟨by rw [he'.comap_apply]; exact measure_lt_top ..⟩
  obtain ⟨f, hf, hr⟩ := UpperCodes.exists_tests (Ω := Θ)
  have hp (p : Expr ℕ) :
      rk (p.eval (fun i => G.cut (f i))) = μ.real (p.eval (fun i => e ⁻¹' f i)) := by
    rw [← G.cut_eval hf, G.rk_cut (p.upperEvent hf), ← map,
      map_measureReal_apply he (p.upperEvent hf).meas, p.preimage]
  obtain ⟨H, -, hc⟩ := exists_of_tests (fun i => (hf i).preimage he e.monotone)
    (fun _ _ hxy => e.le_iff_le.mp (hr _ _ hxy)) hp
  exact ⟨H, ext_tests f hf hr (fun i => (H.cut_map _ he e.monotone (hf i)).trans (hc i))⟩

end OAI.NumberTheory.Langlands.Grid

/-! ## Closure of grids specified on clopen generators -/

namespace OAI.NumberTheory.Langlands.Grid

open MeasureTheory Set Filter Topology
open scoped RankMetric

variable {Ω : Type*} [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [TopologicalSpace Ω] [BorelSpace Ω] [T2Space Ω] [CompactSpace Ω]
  {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]

/-- If cuts converge on countably many clopen generators, we still have a grid. -/
public theorem exists_of_tendsto_cut {ι : Type*} [Countable ι] {f : ι → Set Ω}
    (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    (hc : ∀ i, IsClopen (f i))
    {x : ι → L} {J : Type*} {l : Filter J} [l.NeBot] {G : J → Grid Ω L}
    (ht : ∀ i, Tendsto (fun j => (G j).cut (f i)) l (𝓝 (x i))) :
    ∃ K : Grid Ω L, ∀ i, K.cut (f i) = x i := by
  have hp (p : Expr ι) : Tendsto (fun j => p.eval (fun i => (G j).cut (f i))) l
      (𝓝 (p.eval x)) := by
    induction p with
    | var i => exact ht i
    | top | bot => exact tendsto_const_nhds
    | sup _ _ h k => exact h.sup_nhds k
    | inf _ _ h k => exact h.inf_nhds k
  let m (j) : FiniteMeasure Ω := ⟨(G j).law, inferInstance⟩
  let c : NNReal := ⟨rk (⊤ : L), rk_nonneg _⟩
  have hm (j) : (m j).mass = c := Subtype.ext (G j).total
  let u := Ultrafilter.of l
  obtain ⟨μ, -, hμ⟩ := (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Ω c).ultrafilter_le_nhds
    (u.map m) (le_principal_iff.mpr (show ∀ᶠ j in (u : Filter J), (m j).mass = c from
      Eventually.of_forall hm))
  change Tendsto m u (𝓝 μ) at hμ
  have eq (p : Expr ι) : rk (p.eval x) = (μ : Measure Ω).real (p.eval f) := by
    have t : Tendsto (fun j => (G j).law.real (p.eval f)) u (𝓝 (rk (p.eval x))) := by
      refine (((continuous_rk.tendsto _).comp (hp p)).mono_left (Ultrafilter.of_le l)).congr ?_
      intro j
      rw [Function.comp_apply, ← cut_eval _ hf, rk_cut _ (p.upperEvent hf)]
    let b := BoundedContinuousFunction.mkOfCompact
      ⟨(p.eval f).indicator (1 : Ω → ℝ), (p.isClopen hc).continuous_indicator continuous_const⟩
    have s := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ b
    have integral (ν : Measure Ω) : ∫ ω, b ω ∂ν = ν.real (p.eval f) :=
      integral_indicator_one (p.upperEvent hf).meas
    simp only [integral] at s
    exact tendsto_nhds_unique t s
  obtain ⟨K, -, h⟩ := exists_of_tests hf hr eq
  exact ⟨K, h⟩

end OAI.NumberTheory.Langlands.Grid

/-! ## Joint grid -/

namespace OAI.NumberTheory.Langlands.Grid

open MeasureTheory Set Topology

section

variable {Ω Θ X Y : Type*}
  [Preorder Ω] [MeasurableSpace Ω] [Preorder Θ] [MeasurableSpace Θ]
  [Preorder X] [MeasurableSpace X] [Preorder Y] [MeasurableSpace Y]
  {L : Type*} [CompleteLattice L] [Ranked L]

public theorem map_map_grid (G : Grid Ω L) (f : Ω → Θ) (g : Θ → X) (hf kf hg kg) :
    (G.map f hf kf).map g hg kg = G.map (g ∘ f) (hg.comp hf) (kg.comp kf) := by
  refine Grid.ext _ _ (Measure.map_map hg hf) ?_
  intro s hs
  rw [cut_map _ _ _ _ hs, cut_map _ _ _ _ (hs.preimage hg kg), cut_map _ _ _ _ hs]
  rfl

public theorem Compatible.map_grid {G : Grid Ω L} {a} (h : G.Compatible a) (f : Ω → X) (hf kf) :
    (G.map f hf kf).Compatible a := by
  intro s t hs ht
  rw [cut_map _ _ _ _ (hs.union ht), cut_map _ _ _ _ hs, cut_map _ _ _ _ ht]
  exact h (hs.preimage hf kf) (ht.preimage hf kf)

public theorem Mutual.map_grid {G : Grid Ω L} {H : Grid Θ L} (h : Mutual G H)
    (f : Ω → X) (g : Θ → Y) (hf kf hg kg) :
    Mutual (G.map f hf kf) (H.map g hg kg) where
  left hu := by
    rw [cut_map _ _ _ _ hu]
    exact (h.left (hu.preimage hg kg)).map_grid f hf kf
  right hs := by
    rw [cut_map _ _ _ _ hs]
    exact (h.right (hs.preimage hf kf)).map_grid g hg kg

end

section

abbrev Cube := ℕ → Bool

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {G H : Grid Cube L}

theorem approx (h : Mutual G H) (n : ℕ) :
    ∃ K : Grid (Cube × Cube) L, ∀ i : ℕ, i < n →
      K.cut (Prod.fst ⁻¹' bit i) = G.cut (bit i) ∧ K.cut (Prod.snd ⁻¹' bit i) = H.cut (bit i) := by
  let small (x : Cube) (i : Fin n) := x i
  have hs : Measurable small := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have ks : Monotone small := fun _ _ h i => h i
  let pad (x : Fin n → Bool) (i : ℕ) := if hi : i < n then x ⟨i, hi⟩ else false
  have hp : Measurable (Prod.map pad pad) := measurable_of_finite _
  have kp : Monotone pad := by
    intro x y h i
    dsimp only [pad]
    split
    · exact h _
    · exact le_rfl
  obtain ⟨K, hK⟩ := exists_joint_rect_finite (h.map_grid small small hs ks hs ks)
  refine ⟨K.map _ hp (fun _ _ h => ⟨kp h.1, kp h.2⟩), fun i hi => ?_⟩
  let j : Fin n := ⟨i, hi⟩
  have l : Prod.map pad pad ⁻¹' (Prod.fst ⁻¹' bit i) = bit j ×ˢ univ := by
    ext; simp [bit, pad, hi, j]
  have r : Prod.map pad pad ⁻¹' (Prod.snd ⁻¹' bit i) = univ ×ˢ bit j := by
    ext; simp [bit, pad, hi, j]
  constructor
  · erw [cut_map _ _ _ _ (upperEvent_bit i).fst, l, hK _ _ (upperEvent_bit j) .univ, cut_univ,
      inf_top_eq, cut_map _ _ _ _ (upperEvent_bit j)]
    rfl
  · erw [cut_map _ _ _ _ (upperEvent_bit i).snd, r, hK _ _ .univ (upperEvent_bit j), cut_univ,
      top_inf_eq, cut_map _ _ _ _ (upperEvent_bit j)]
    rfl


open Filter in
theorem joint_cube (h : Mutual G H) : ∃ K, Joint G H K := by
  let := Ranked.metricSpace L
  choose V hv using approx h
  let f : ℕ ⊕ ℕ → Set (Cube × Cube) :=
    Sum.elim (fun i => Prod.fst ⁻¹' bit i) (fun i => Prod.snd ⁻¹' bit i)
  let a : ℕ ⊕ ℕ → L := Sum.elim (fun i => G.cut (bit i)) (fun i => H.cut (bit i))
  have hf : ∀ i, UpperEvent (f i) := by
    rintro (i|i)
    · exact (upperEvent_bit i).fst
    · exact (upperEvent_bit i).snd
  have hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y := fun _ _ e =>
    ⟨le_of_bit (fun i => e (.inl i)), le_of_bit (fun i => e (.inr i))⟩
  have hc : ∀ i, IsClopen (f i) := by
    rintro (i|i)
    · exact (isClopen_bit i).preimage continuous_fst
    · exact (isClopen_bit i).preimage continuous_snd
  have ht (i) : Tendsto (fun n => (V n).cut (f i)) atTop (𝓝 (a i)) := by
    refine tendsto_const_nhds.congr' ?_
    cases i with
    | inl i => exact (eventually_gt_atTop i).mono fun n hn => (hv n i hn).1.symm
    | inr i => exact (eventually_gt_atTop i).mono fun n hn => (hv n i hn).2.symm
  obtain ⟨K, hK⟩ := exists_of_tendsto_cut hf hr hc ht
  refine ⟨K, ?_, ?_⟩
  · refine ext_tests bit upperEvent_bit (fun _ _ => le_of_bit) ?_
    exact fun i => (cut_map _ _ _ _ (upperEvent_bit i)).trans (hK (.inl i))
  · refine ext_tests bit upperEvent_bit (fun _ _ => le_of_bit) ?_
    exact fun i => (cut_map _ _ _ _ (upperEvent_bit i)).trans (hK (.inr i))

end

theorem support {Ω X Y : Type*}
    [Preorder Ω] [MeasurableSpace Ω] [Preorder X] [MeasurableSpace X]
    [Preorder Y] [MeasurableSpace Y]
    {L : Type*} [CompleteLattice L] [Ranked L]
    {G : Grid Ω L} {K : Grid X L} {e : Ω → Y} (he : MeasurableEmbedding e)
    {ke : Monotone e} {p : X → Y} {hp kp}
    (hm : K.map p hp kp = G.map e he.measurable ke) :
    ∀ᵐ x ∂K.law, p x ∈ range e := by
  have h : K.law.map p = G.law.map e := congrArg Grid.law hm
  have hr : MeasurableSet {y | y ∈ range e} := he.measurableSet_range
  rw [← ae_map_iff hp.aemeasurable hr, h, ae_map_iff he.measurable.aemeasurable hr]
  exact Filter.Eventually.of_forall mem_range_self


variable {Ω Θ : Type*}
  [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [PartialOrder Θ] [MeasurableSpace Θ] [StandardBorelSpace Θ]
  {L : Type*} [CompleteLattice L] [Ranked L]

/-- Sufficiency in the criterion for joining grids. -/
public theorem exists_joint [CutOK L] [UpperCodes Ω] [UpperCodes Θ]
    {G : Grid Ω L} {H : Grid Θ L}
    (h : Mutual G H) : ∃ K, Joint G H K := by
  have : UpperCodes Bool := UpperCodes.of_countable
  obtain ⟨f, hf⟩ := UpperCodes.exists_code Ω
  obtain ⟨g, hg⟩ := UpperCodes.exists_code Θ
  obtain ⟨V, hv⟩ := joint_cube
    (h.map_grid f g hf.measurable f.monotone hg.measurable g.monotone)
  let e : Ω × Θ ↪o Cube × Cube := OrderEmbedding.ofMapLEIff (Prod.map f g)
    (fun _ _ => and_congr f.le_iff_le g.le_iff_le)
  have he : Measurable e := hf.measurable.prodMap hg.measurable
  have ha : ∀ᵐ z ∂V.law, z ∈ range e := by
    filter_upwards [support hf hv.fst, support hg hv.snd] with z h₁ h₂
    obtain ⟨x, hx⟩ := h₁
    obtain ⟨y, hy⟩ := h₂
    exact ⟨(x, y), Prod.ext hx hy⟩
  obtain ⟨K, rfl⟩ := V.exists_pullback e he ha
  refine ⟨K, map_injective_of_embedding f hf.measurable ?_,
    map_injective_of_embedding g hg.measurable ?_⟩
  · dsimp only
    rw [map_map_grid, ← hv.fst, map_map_grid]
    rfl
  · dsimp only
    rw [map_map_grid, ← hv.snd, map_map_grid]
    rfl

end OAI.NumberTheory.Langlands.Grid
