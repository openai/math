module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix

namespace OAI

/-!
# Constant rank in a trace medium

Abstraction used for probe saturation.
-/

noncomputable section

namespace Yamabe.Continuation.ResolventProbe.Saturation

open Set Module Filter Topology
open scoped RealInnerProductSpace

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[expose] public section

/-- Context for the trace barrier proof. Sections of a vector bundle are
represented by raw functions `X → V` in an arbitrary orthonormal gauge,
which need not be continuous. -/
structure LaplacianData (X V : Type) [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Twice continuously differentiable sections -/
  regularSections : Submodule ℝ (X → V)
  /-- Continuous sections -/
  continuousSections : Submodule ℝ (X → V)
  reg_le : regularSections ≤ continuousSections
  cont_inn {s t} : s ∈ continuousSections → t ∈ continuousSections → Continuous fun x => ⟪s x, t x⟫
  /-- Vector Laplace operator, negative semidefinite convention -/
  laplacian : (X → V) → X → V
  lap_cnt {s} : s ∈ regularSections → laplacian s ∈ continuousSections
  lap_add {s t} : s ∈ regularSections → t ∈ regularSections → laplacian (s + t) = laplacian s + laplacian t
  lap_smul {s} : s ∈ regularSections → ∀ a : ℝ, laplacian (a • s) = a • laplacian s
  /-- Weak maximum principle for tuples -/
  maximum_principle {k : ℕ} (s : Fin k → X → V) (hs : ∀ i, s i ∈ regularSections) (x : X)
    (hmax : ∀ y, ∑ i, ‖s i y‖ ^ 2 ≤ ∑ i, ‖s i x‖ ^ 2) :
    ∑ i, ⟪s i x, laplacian (s i) x⟫ ≤ 0
  /-- Scalar weights for partitions -/
  smooth : (X → ℝ) → Prop
  partition (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (S : Finset X) (w : X → X → ℝ), (∀ y, smooth (w y)) ∧
    (∀ y z, 0 ≤ w y z) ∧ (∀ z, ∑ y ∈ S, w y z = 1) ∧
    (∀ y z, w y z ≠ 0 → z ∈ U y)
  /-- Barrier sections for a proper closed set: orthonormal up to a scalar,
  peaking at a specified point of this set and with strictly positive Laplacian pairings. -/
  barrier (F : Set X) (hn : F.Nonempty) (hc : IsClosed F) (hp : F ≠ univ) :
    ∃ x ∈ F,
    ∀ {k : ℕ} (v : Fin k → V), Orthonormal ℝ v →
      ∀ (c : ℝ), 1 < c →
      ∃ (s τ : Fin k → X → V) (φ : X → ℝ),
        (∀ i, s i ∈ regularSections) ∧
        (∀ y, Orthonormal ℝ (fun i => τ i y)) ∧
        (∀ i y, s i y = φ y • τ i y) ∧
        (∀ y, |φ y| ≤ c) ∧
        (∀ i, s i x = v i) ∧
        (∀ y ∈ F, y ≠ x → |φ y| < 1) ∧
        (∀ i, 0 < ⟪s i x, laplacian (s i) x⟫)

namespace LaplacianData

variable (T : LaplacianData X V)

def helm (ε : ℝ) (s : X → V) : X → V :=
  s - ε • T.laplacian s

/-- A space of regular sections closed under weighted resolvents. -/
structure Saturated (M : Submodule ℝ (X → V)) : Prop where
  regular : M ≤ T.regularSections
  solve {ε : ℝ} (hε : 0 < ε) {p : X → V} (hp : p ∈ M)
    {a : X → ℝ} (ha : T.smooth a) :
    ∃ u ∈ M, T.helm ε u = a • p

end LaplacianData

/-- Space of point values. -/
def fiber (M : Submodule ℝ (X → V)) (x : X) : Submodule ℝ V :=
  M.map (LinearMap.proj x)

end

omit [TopologicalSpace X] in
public theorem mem_fiber {M : Submodule ℝ (X → V)} {x : X} {w : V} :
    w ∈ fiber M x ↔ ∃ p ∈ M, p x = w :=
  Iff.rfl

omit [TopologicalSpace X] in
public theorem fiber_span_range {ι : Type} (s : ι → X → V) (x : X) :
    fiber (Submodule.span ℝ (range s)) x =
      Submodule.span ℝ (range fun i => s i x) := by
  rw [fiber, Submodule.map_span, ← range_comp]
  rfl

/-! ## Linearity and generating a saturated space -/

namespace LaplacianData

section

variable (T : LaplacianData X V)

public theorem helm_zero (ε : ℝ) : T.helm ε 0 = 0 := by
  have h : T.laplacian 0 = 0 := by
    simpa only [zero_smul] using T.lap_smul T.regularSections.zero_mem 0
  simp [helm, h]

theorem helm_smul (ε : ℝ) {s} (hs : s ∈ T.regularSections) (a : ℝ) :
    T.helm ε (a • s) = a • T.helm ε s := by
  rw [helm, helm, T.lap_smul hs, smul_sub, smul_comm ε]

theorem helm_add (ε : ℝ) {s t} (hs : s ∈ T.regularSections) (ht : t ∈ T.regularSections) :
    T.helm ε (s + t) = T.helm ε s + T.helm ε t := by
  rw [helm, helm, helm, T.lap_add hs ht, smul_add, add_sub_add_comm]

theorem helm_sub (ε : ℝ) {s t} (hs : s ∈ T.regularSections) (ht : t ∈ T.regularSections) :
    T.helm ε (s - t) = T.helm ε s - T.helm ε t := by
  rw [eq_sub_iff_add_eq, ← T.helm_add ε (T.regularSections.sub_mem hs ht) ht, sub_add_cancel]

theorem helm_cnt (ε : ℝ) {s} (hs : s ∈ T.regularSections) : T.helm ε s ∈ T.continuousSections :=
  T.continuousSections.sub_mem (T.reg_le hs) (T.continuousSections.smul_mem ε (T.lap_cnt hs))

public theorem cont_norm_sq {s} (hs : s ∈ T.continuousSections) :
    Continuous fun x => ‖s x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using T.cont_inn hs hs

variable {M : Submodule ℝ (X → V)}

def solvable (hr : M ≤ T.regularSections) (ε : ℝ) : Submodule ℝ (X → V) where
  carrier := {f | ∃ u ∈ M, T.helm ε u = f}
  zero_mem' := ⟨0, M.zero_mem, T.helm_zero ε⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨_, M.add_mem hu hv, T.helm_add ε (hr hu) (hr hv)⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    exact ⟨_, M.smul_mem c hu, T.helm_smul ε (hr hu) c⟩

public theorem saturated_span_range {ι : Type} (s : ι → X → V) (hr : ∀ i, s i ∈ T.regularSections)
    (hstep : ∀ (i : ι) (ε : ℝ), 0 < ε → ∀ a, T.smooth a →
      ∃ j, T.helm ε (s j) = a • s i) :
    T.Saturated (Submodule.span ℝ (range s)) := by
  have hr' : Submodule.span ℝ (range s) ≤ T.regularSections :=
    Submodule.span_le.mpr <| range_subset_iff.mpr hr
  refine ⟨hr', ?_⟩
  intro ε hε p hp a ha
  change a • p ∈ T.solvable hr' ε
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hstep i ε hε a ha
    exact ⟨s j, Submodule.subset_span (mem_range_self _), hj⟩
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 =>
    rw [smul_add]
    exact Submodule.add_mem _ h1 h2
  | smul c _ _ h =>
    rw [smul_comm a c]
    exact Submodule.smul_mem _ c h

variable {k : ℕ}

/-! ## Resolvent maximum principle modulo a saturated space

A hypothesis holding up to the fiber at each point is transferred by partition of unity
to the same strict estimate up to a solvable section globally.
-/

private theorem sqJensen {ι : Type} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ha1 : ∑ i ∈ S, a i = 1) (v : ι → V) :
    ‖∑ i ∈ S, a i • v i‖ ^ 2 ≤ ∑ i ∈ S, a i * ‖v i‖ ^ 2 := by
  let x := ∑ i ∈ S, a i • v i
  have h (i : ι) :
      2 * ⟪x, a i • v i⟫ - a i * ‖x‖ ^ 2 ≤ a i * ‖v i‖ ^ 2 := by
    rw [real_inner_smul_right]
    have h0 := sq_nonneg ‖x - v i‖
    rw [norm_sub_sq_real] at h0
    linear_combination mul_nonneg (ha i) h0
  have hs := Finset.sum_le_sum (s := S) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← Finset.sum_mul, ha1] at hs
  change 2 * ⟪x, x⟫ - _ ≤ _ at hs
  rw [real_inner_self_eq_norm_sq] at hs
  change ‖x‖ ^ 2 ≤ _
  linarith only [hs]

private theorem jensen_lt {ι : Type} (S : Finset ι) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    (ha1 : ∑ j ∈ S, a j = 1) (v : ι → Fin k → V)
    (r : ℝ) (h : ∀ j, a j ≠ 0 → ∑ i, ‖v j i‖ ^ 2 < r) :
    ∑ i, ‖∑ j ∈ S, a j • v j i‖ ^ 2 < r := calc
  _ ≤ ∑ i, ∑ j ∈ S, a j * ‖v j i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => sqJensen S a ha ha1 (fun j => v j i)
  _ = ∑ j ∈ S, a j * ∑ i, ‖v j i‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  _ < ∑ j ∈ S, a j * r := by
    apply Finset.sum_lt_sum
    · intro j hj
      by_cases haz : a j = 0
      · simp only [haz, zero_mul, le_rfl]
      · exact mul_le_mul_of_nonneg_left (h j haz).le (ha j)
    · obtain ⟨j, hj, haj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ j ∈ S, a j ≠ 0 by rw [ha1]; exact one_ne_zero)
      exact ⟨j, hj, mul_lt_mul_of_pos_left (h j haj) (lt_of_le_of_ne (ha j) haj.symm)⟩
  _ = r := by rw [← Finset.sum_mul, ha1, one_mul]

private theorem transfer (hM : T.Saturated M) (f : Fin k → X → V)
    (hf : ∀ i, f i ∈ T.continuousSections) (r : ℝ)
    (hp : ∀ x, ∃ p : Fin k → V, (∀ i, p i ∈ fiber M x) ∧
      ∑ i, ‖f i x - p i‖ ^ 2 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin k → X → V, (∀ i, u i ∈ M) ∧
      ∀ z, ∑ i, ‖f i z - T.helm ε (u i) z‖ ^ 2 < r := by
  have hl (y : X) : ∃ p : Fin k → X → V, (∀ i, p i ∈ M) ∧
      ∑ i, ‖f i y - p i y‖ ^ 2 < r := by
    obtain ⟨v, hv, hvlt⟩ := hp y
    choose p hp hpe using fun i => mem_fiber.mp (hv i)
    exact ⟨p, hp, by simp_rw [hpe]; exact hvlt⟩
  choose p hp hpl using hl
  let U (y : X) := {z | ∑ i, ‖f i z - p y i z‖ ^ 2 < r}
  have hU (y : X) : U y ∈ 𝓝 y := by
    have hc : Continuous fun z => ∑ i, ‖f i z - p y i z‖ ^ 2 := by
      apply continuous_finsetSum
      intro i _
      exact T.cont_norm_sq <|
        T.continuousSections.sub_mem (hf i) (T.reg_le (hM.regular (hp y i)))
    exact (isOpen_lt hc continuous_const).mem_nhds (hpl y)
  obtain ⟨S, a, has, ha0, ha1, haU⟩ := T.partition U hU
  have hs (i : Fin k) :
      ∃ u ∈ M, T.helm ε u = ∑ y ∈ S, a y • p y i := by
    exact (T.solvable hM.regular ε).sum_mem fun y _ => hM.solve hε (hp y i) (has y)
  choose u hu he using hs
  refine ⟨u, hu, fun z => ?_⟩
  have hid (i : Fin k) : f i z - T.helm ε (u i) z =
      ∑ y ∈ S, a y z • (f i z - p y i z) := by
    simp_rw [he, Finset.sum_apply, Pi.smul_apply', smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ha1, one_smul]
  simp_rw [hid]
  exact jensen_lt S (fun y => a y z) (fun y => ha0 y z) (ha1 z)
    (fun y i => f i z - p y i z) r (fun y => haU y z)

variable [CompactSpace X]

private theorem resolvent_lt (s : Fin k → X → V) (hs : ∀ i, s i ∈ T.regularSections)
    {r ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ x, ∑ i, ‖T.helm ε (s i) x‖ ^ 2 < r)
    (x : X) : ∑ i, ‖s i x‖ ^ 2 < r := by
  have hc : Continuous fun x => ∑ i, ‖s i x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => T.cont_norm_sq (T.reg_le (hs i))
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ hc.continuousOn
  refine lt_of_le_of_lt (hz (mem_univ x)) (lt_of_le_of_lt ?_ (hh z))
  have htr := T.maximum_principle s hs z (fun y => hz (mem_univ y))
  simp_rw [helm, Pi.sub_apply, Pi.smul_apply, norm_sub_sq_real, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_right <| neg_nonneg.mpr <|
    mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hε htr)

public theorem quotient_lt (hM : T.Saturated M)
    (s : Fin k → X → V) (hs : ∀ i, s i ∈ T.regularSections)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ)
    (hp : ∀ y, ∃ p : Fin k → V, (∀ i, p i ∈ fiber M y) ∧
      ∑ i, ‖T.helm ε (s i) y - p i‖ ^ 2 < r)
    (x : X) (ho : ∀ i, s i x ∈ (fiber M x)ᗮ) :
    ∑ i, ‖s i x‖ ^ 2 < r := by
  obtain ⟨u, hu, h⟩ := T.transfer hM (fun i => T.helm ε (s i))
    (fun i => T.helm_cnt _ (hs i)) r hp hε
  have hru (i : Fin k) := hM.regular (hu i)
  refine lt_of_le_of_lt ?_ (T.resolvent_lt (fun i => s i - u i)
    (fun i => T.regularSections.sub_mem (hs i) (hru i)) hε.le ?_ x)
  · apply Finset.sum_le_sum
    intro i _
    have hm : u i x ∈ fiber M x := mem_fiber.mpr ⟨_, hu i, rfl⟩
    rw [Pi.sub_apply, norm_sub_sq_real, real_inner_comm, ho i _ hm, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro y
    simpa only [show ∀ i, T.helm ε (s i - u i) =
      T.helm ε (s i) - T.helm ε (u i) from fun i => T.helm_sub ε (hs i) (hru i),
      Pi.sub_apply] using h y

end

/-! ## Preparing to apply the maximum principle to barriers -/

variable [FiniteDimensional ℝ V]

private theorem eventually_rank_ge (T : LaplacianData X V) {M : Submodule ℝ (X → V)}
    (hM : M ≤ T.continuousSections) (x : X) :
    ∀ᶠ y in 𝓝 x, finrank ℝ (fiber M x) ≤ finrank ℝ (fiber M y) := by
  let b := finBasis ℝ (fiber M x)
  choose s hs he using fun i => mem_fiber.mp (b i).property
  let g (y : X) := (Matrix.gram ℝ fun i => s i y).det
  have hc : Continuous g :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      T.cont_inn (hM (hs i)) (hM (hs j)))
  have hx : g x ≠ 0 := by
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    simp_rw [he]
    exact b.linearIndependent.map' (fiber M x).subtype (by simp)
  filter_upwards [hc.continuousAt.eventually_ne hx] with y hy
  let v i : fiber M y := ⟨s i y, mem_fiber.mpr ⟨_, hs i, rfl⟩⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (fiber M y).subtype
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hy)
  simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank

variable {k : ℕ}

/-- Projecting an orthonormal frame off a subspace, squared norm ≤ codimension. -/
private theorem approx_frame {v : Fin k → V} (hv : Orthonormal ℝ v) (N : Submodule ℝ V) :
    ∃ p : Fin k → V, (∀ i, p i ∈ N) ∧
      ∑ i, ‖v i - p i‖ ^ 2 ≤ (finrank ℝ Nᗮ : ℝ) := by
  let b := stdOrthonormalBasis ℝ Nᗮ
  have he (u : V) :
      ‖u - N.starProjection u‖ ^ 2 = ∑ j, ‖⟪u, (b j : V)⟫‖ ^ 2 := by
    have e : u - N.starProjection u = Nᗮ.starProjection u := by
      rw [sub_eq_iff_eq_add, add_comm, Submodule.starProjection_add_starProjection_orthogonal]
    rw [e]
    change ‖Nᗮ.orthogonalProjectionOnto u‖ ^ 2 = _
    rw [← b.sum_sq_norm_inner_left]
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  refine ⟨fun i => N.starProjection (v i), fun i => (N.orthogonalProjectionOnto _).property, ?_⟩
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ =>
    hv.sum_inner_products_le (b j : V)) ?_
  change ∑ j, ‖b j‖ ^ 2 ≤ _
  simp

omit [FiniteDimensional ℝ V] in
private theorem young (u v : V) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖u - ε • v‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 + (ε + ε ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε]
  have h := sq_nonneg ‖u + v‖
  rw [norm_add_sq_real] at h
  linear_combination mul_nonneg hε h

variable [CompactSpace X]

omit [FiniteDimensional ℝ V] in
private theorem small_perturb (T : LaplacianData X V) (s : Fin k → X → V)
    (hs : ∀ i, s i ∈ T.regularSections) {c : ℝ} (hc : c < (k : ℝ)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y (p : Fin k → V),
      ∑ i, ‖s i y - p i‖ ^ 2 ≤ c →
      ∑ i, ‖T.helm ε (s i) y - p i‖ ^ 2 < (k : ℝ) := by
  have hf : Continuous fun y => ∑ i, ‖T.laplacian (s i) y‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => T.cont_norm_sq (T.lap_cnt (hs i))
  obtain ⟨D, hD⟩ := (isCompact_range hf).bddAbove
  have hh : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + ε) * c + (ε + ε ^ 2) * D < (k : ℝ) :=
    nhdsWithin_le_nhds ((isOpen_lt
      (show Continuous fun ε : ℝ => (1 + ε) * c + (ε + ε ^ 2) * D by fun_prop)
      continuous_const).mem_nhds (by simpa using hc))
  filter_upwards [hh, self_mem_nhdsWithin] with ε hlt hε
  change 0 < ε at hε
  intro y p hp
  calc
    _ ≤ ∑ i, ((1 + ε) * ‖s i y - p i‖ ^ 2 +
        (ε + ε ^ 2) * ‖T.laplacian (s i) y‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [helm, Pi.sub_apply, Pi.smul_apply, sub_right_comm]
      exact young _ _ hε.le
    _ ≤ (1 + ε) * c + (ε + ε ^ 2) * D := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left (hD (mem_range_self y)) (by positivity))
    _ < _ := hlt

omit [FiniteDimensional ℝ V] [CompactSpace X] in
private theorem shrink_on (T : LaplacianData X V) (s : X → V) (hs : s ∈ T.regularSections)
    {F : Set X} (hF : IsCompact F)
    (h : ∀ y ∈ F, ‖s y‖ < 1 ∨ (‖s y‖ = 1 ∧ 0 < ⟪s y, T.laplacian s y⟫)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ F, ‖T.helm ε s y‖ ^ 2 < 1 := by
  let A (y : X) := ‖s y‖ ^ 2
  let B (p : ℝ × X) := -(2 * ⟪s p.2, T.laplacian s p.2⟫) + p.1 * ‖T.laplacian s p.2‖ ^ 2
  have hA : Continuous A := T.cont_norm_sq (T.reg_le hs)
  have hB : Continuous B :=
    (continuous_const.mul ((T.cont_inn (T.reg_le hs) (T.lap_cnt hs)).comp
      continuous_snd)).neg.add (continuous_fst.mul
      ((T.cont_norm_sq (T.lap_cnt hs)).comp continuous_snd))
  let U := {p : ℝ × X | A p.2 + p.1 * B p < 1} ∪ {p | B p < 0}
  have hU : IsOpen U :=
    (isOpen_lt ((hA.comp continuous_snd).add (continuous_fst.mul hB)) continuous_const).union
      (isOpen_lt hB continuous_const)
  have hsub : {0} ×ˢ F ⊆ U := by
    rintro ⟨ε, y⟩ ⟨he, hy⟩
    change ε = 0 at he
    subst ε
    rcases h y hy with hy' | ⟨_, hy'⟩
    · left
      simp only [mem_ofPred_eq, zero_mul, add_zero, A]
      exact pow_lt_one₀ (norm_nonneg _) hy' (by decide)
    · right
      simp only [mem_ofPred_eq, B, zero_mul, add_zero, neg_lt_zero]
      exact mul_pos (by norm_num) hy'
  obtain ⟨I, W, hI, _, h0, hW, hiw⟩ := generalized_tube_lemma isCompact_singleton hF hU hsub
  filter_upwards [nhdsWithin_le_nhds (hI.mem_nhds (h0 rfl)), self_mem_nhdsWithin]
    with ε hεI hε
  change 0 < ε at hε
  intro y hy
  calc
    _ = A y + ε * B (ε, y) := by
      rw [helm, Pi.sub_apply, Pi.smul_apply, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_of_nonneg hε.le]
      unfold A B
      ring
    _ < 1 := by
      rcases hiw (mk_mem_prod hεI (hW hy)) with hu | hu
      · exact hu
      · have hle : A y ≤ 1 := by
          apply pow_le_one₀ (norm_nonneg _)
          rcases h y hy with h'|h'
          · exact h'.le
          · exact h'.1.le
        exact lt_of_lt_of_le (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hε hu)) hle

private theorem approx_scaled {v : Fin k → V} (hv : Orthonormal ℝ v)
    (N : Submodule ℝ V) (hN : finrank ℝ Nᗮ < k)
    (a c : ℝ) (ha : |a| ≤ c) :
    ∃ p : Fin k → V, (∀ i, p i ∈ N) ∧
      ∑ i, ‖a • v i - p i‖ ^ 2 ≤ c ^ 2 * ((k : ℝ) - 1) := by
  obtain ⟨p, hp, hb⟩ := approx_frame hv N
  refine ⟨fun i => a • p i, fun i => N.smul_mem _ (hp i), ?_⟩
  simp_rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (hb.trans ?_)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [le_sub_iff_add_le]
  exact_mod_cast hN

private theorem choose_c (k : ℕ) :
    ∃ c : ℝ, 1 < c ∧ c ^ 2 * ((k : ℝ) - 1) < (k : ℝ) := by
  have hc : Continuous fun c : ℝ => c ^ 2 * ((k : ℝ) - 1) := by fun_prop
  have h : ∀ᶠ c in 𝓝[>] (1 : ℝ), c ^ 2 * ((k : ℝ) - 1) < k :=
    nhdsWithin_le_nhds ((isOpen_lt hc continuous_const).mem_nhds (by simp))
  exact (eventually_mem_nhdsWithin.and h).exists

/-! ## The trace barrier proof -/

private theorem rank_le (T : LaplacianData X V) {M : Submodule ℝ (X → V)} (hM : T.Saturated M)
    (a b : X) :
    finrank ℝ (fiber M a) ≤ finrank ℝ (fiber M b) := by
  by_contra hab
  let F := {y | finrank ℝ (fiber M y) ≤ finrank ℝ (fiber M b)}
  have hf : IsClosed F := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [T.eventually_rank_ge (hM.regular.trans T.reg_le) y] with z hz
    exact fun h => hy (hz.trans h)
  have ha : a ∉ F := hab
  obtain ⟨x, hx, hbar⟩ := T.barrier F ⟨b, by simp [F]⟩ hf (fun h => ha (h.symm ▸ mem_univ a))
  let d := finrank ℝ (fiber M x)ᗮ
  have hd (y : X) (hy : y ∉ F) : finrank ℝ (fiber M y)ᗮ < d := by
    have h1 := (fiber M x).finrank_add_finrank_orthogonal
    have h2 := (fiber M y).finrank_add_finrank_orthogonal
    simp only [F, mem_ofPred_eq] at hx hy
    omega
  have : NeZero d := ⟨(Nat.zero_le _ |>.trans_lt (hd a ha)).ne'⟩
  let B := stdOrthonormalBasis ℝ (fiber M x)ᗮ
  let v (i : Fin d) := (B i : V)
  have hv : Orthonormal ℝ v := B.orthonormal
  obtain ⟨c, hc, hc'⟩ := choose_c d
  obtain ⟨s, τ, φ, hs, ht, he, hp, he', hp', hpos⟩ := hbar v hv c hc
  have hn (i : Fin d) : ‖s i x‖ = 1 := by rw [he', hv.norm_eq_one]
  have ho (i : Fin d) : s i x ∈ (fiber M x)ᗮ := by rw [he']; exact (B i).property
  have hshrink : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ y ∈ F, ‖T.helm ε (s i) y‖ ^ 2 < 1 := by
    apply eventually_all.mpr
    intro i
    apply T.shrink_on (s i) (hs i) hf.isCompact
    intro y hy
    by_cases h : y = x
    · subst y; exact Or.inr ⟨hn i, hpos i⟩
    · left
      have hu : ‖τ i y‖ = 1 := (ht y).norm_eq_one i
      rw [he, norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact hp' y hy h
  obtain ⟨ε, hε, hsε, heε⟩ := (eventually_mem_nhdsWithin.and
    (hshrink.and (T.small_perturb s hs hc'))).exists
  have bad : (d : ℝ) < (d : ℝ) := by
    have hsum : ∑ i, ‖s i x‖ ^ 2 = (d : ℝ) := by simp [hn]
    refine lt_of_eq_of_lt hsum.symm (T.quotient_lt hM s hs hε (d : ℝ) ?_ x ho)
    intro y
    by_cases hy : y ∈ F
    · refine ⟨fun _ => 0, fun _ => Submodule.zero_mem _, ?_⟩
      simp_rw [sub_zero]
      exact lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => hsε i y hy)) (by simp)
    · obtain ⟨p, hp, hb⟩ := approx_scaled (ht y) _ (hd y hy) _ _ (hp y)
      exact ⟨p, hp, heε _ _ (by simp_rw [he]; exact hb)⟩
  exact lt_irrefl _ bad

public theorem rank_eq (T : LaplacianData X V) {M : Submodule ℝ (X → V)} (hM : T.Saturated M)
    (x y : X) :
    finrank ℝ (fiber M x) = finrank ℝ (fiber M y) :=
  le_antisymm (T.rank_le hM x y) (T.rank_le hM y x)

end LaplacianData

end Yamabe.Continuation.ResolventProbe.Saturation

end

end OAI
