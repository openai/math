module

public import OAI.Analysis.Fredholm.Index
public import OAI.Yamabe.Elliptic.SmoothKernel
public import OAI.Yamabe.Elliptic.SobolevLaplacian
public import OAI.Yamabe.Elliptic.AdjointDef
public import OAI.Yamabe.Elliptic.L2Pairing
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Elliptic.Adjoint
import OAI.Yamabe.Elliptic.LargeMass
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Yamabe.Elliptic.FredholmAlternative

namespace OAI

/-!
Global regularity and the Fredholm alternative follow from the estimates for the shifted
Laplacian.
-/

noncomputable section

namespace Yamabe.Elliptic.Fredholm

open Yamabe Yamabe.Manifolds Yamabe.Sobolev
open Function

sobModels X E

variable
  {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {D' : (X → W) → X → V}
  {σ : X → (E →L[ℝ] ℝ) → V → W} {σ' : X → (E →L[ℝ] ℝ) → W → V}
  {g : Riemannian X} {h : X → Gram V} {k : X → Gram W}
  (hD : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
  (hA : Adjoint g P Q h k D σ D' σ')
  (hinj : ∀ x ξ, ξ ≠ 0 → Injective (σ x ξ))
  (hbij : ∀ x ξ, ξ ≠ 0 → Bijective (σ x ξ))

open Module (finrank)

variable [MeasurableSpace X] [BorelSpace X]

section

include hD hP hQ

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] hP
    hQ [MeasurableSpace X] [BorelSpace X] in
public theorem mem_smoothKernel {u : X → V} :
    u ∈ smoothKernel P D ↔ P.SmoothSection ⊤ u ∧ D u = 0 := by
  constructor
  · intro hu
    unfold smoothKernel at hu
    induction hu using Submodule.span_induction with
    | mem _ h => exact h
    | zero =>
      refine ⟨Bundle.smoothSection_zero, ?_⟩
      funext x
      exact hD.zero x
    | add f g _ _ hf hg =>
      refine ⟨hf.1.add hg.1, ?_⟩
      funext x
      rw [hD.add ((hf.1 x).of_le le_top) ((hg.1 x).of_le le_top), hf.2, hg.2]
      exact add_zero _
    | smul t f _ hf =>
      refine ⟨hf.1.const_smul t, ?_⟩
      funext x
      rw [hD.smul t ((hf.1 x).of_le le_top), hf.2]
      exact smul_zero _
  · exact fun hu => Submodule.subset_span hu

end

variable [CompactSpace X] [Boundaryless X]
include E

/-! ## Helpers -/

section

include hP

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem cont2 {m : ℕ} [HighOrder m] (u : P.SobolevSections m) : P.SmoothSection 2 u := by
  apply u.property.smoothSection hP
  have := high_order m
  exact_mod_cast (show (2:ℕ) + 4 ≤ m by omega)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem cont1 {m : ℕ} [HighOrder m] (u : P.SobolevSections m) : P.SmoothSection 1 u :=
  (cont2 hP u).of_le (by decide)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem cont0 {m : ℕ} [HighOrder m] (u : P.SobolevSections m) : P.SmoothSection 0 u :=
  (cont2 hP u).of_le bot_le

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem smooth_of_all {u : X → V} (hu : ∀ (m : ℕ) [HighOrder m], P.SobolevSection (m+2) u) :
    P.SmoothSection ⊤ u := by
  apply Bundle.smoothSection_of_sob hP 16
  intro m hm
  have : HighOrder m := ⟨hm⟩
  exact (hu m).lower hP (by omega)

include hD hQ

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [FiniteDimensional ℝ W] hQ [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] in
theorem c1_section_apply {u : X → V} (hu : P.SmoothSection 2 u) : Q.SmoothSection 1 (D u) :=
  fun x => hD.regular hP (hu x)

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [FiniteDimensional ℝ W] hQ [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] in
theorem continuous_section_apply {u : X → V} (hu : P.SmoothSection 1 u) : Q.SmoothSection 0 (D u) :=
  fun x => hD.regular hP (hu x)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem sobolevOperator_val {m : ℕ} [HighOrder m] (u : P.SobolevSections (m+1)) :
    (sobolevOperator m P Q D u).val = D u := by
  funext x
  exact hD.sobolevOperator_apply hP hQ u x

end

/-! ## The L² pairing on Sobolev fields -/

section

variable (hg : g.SmoothMetric ⊤) (hh : P.SmoothFiberMetric ⊤ h)

-- Use explicit parameters for defs.
def functional (hP : P.Regular ⊤) (hg : g.SmoothMetric ⊤) (hh : P.SmoothFiberMetric ⊤ h)
    (m : ℕ) [HighOrder m] {u : X → V} (hu : P.SmoothSection 0 u) : Module.Dual ℝ (P.SobolevSections m) where
  toFun v := l2Pairing g h u v
  map_add' v w := l2Pairing_add_right hg hP hh hu (cont0 hP v) (cont0 hP w)
  map_smul' t v := l2Pairing_smul_right g h t u v

def pair (hP : P.Regular ⊤) (hg : g.SmoothMetric ⊤) (hh : P.SmoothFiberMetric ⊤ h)
    (m : ℕ) [HighOrder m] : P.SobolevSections (m+2) →ₗ[ℝ] Module.Dual ℝ (P.SobolevSections m) where
  toFun u := functional hP hg hh m (cont0 hP u)
  map_add' u v := LinearMap.ext fun w =>
    l2Pairing_add_left hg hP hh (cont0 hP u) (cont0 hP v) (cont0 hP w)
  map_smul' t u := LinearMap.ext fun w =>
    l2Pairing_smul_left g h t u w

omit [DimensionLEFour E] [LocallyCompactSpace X] [Boundaryless X] [FiniteDimensional ℝ V] in
theorem l2Pairing_self_nonneg (hg : g.SmoothMetric ⊤) (hP : P.Regular ⊤)
    (hh : P.SmoothFiberMetric ⊤ h)
    {u : X → V} (hu : P.SmoothSection 0 u) : 0 ≤ l2Pairing g h u u := by
  by_cases h : u = 0
  · rw [h, l2Pairing_zero_right]
  · exact (l2Pairing_self_pos hg hP hh hu h).le

omit E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [FiniteDimensional ℝ V] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] in
theorem gram (hh : P.SmoothFiberMetric ⊤ h) (x : X) : IsGram (h x) :=
  (hh x).2.self_of_nhdsWithin (Set.mem_insert _ _)

include hP hg hh

omit [Boundaryless X] in
theorem functional_injective {m : ℕ} [HighOrder m] {u v : X → V} (hu : P.SmoothSection 0 u)
    (hv : P.SmoothSection 0 v)
    (eq : functional hP hg hh m hu = functional hP hg hh m hv) : u = v := by
  rw [← sub_eq_zero]
  apply eq_zero_of_l2Pairing_eq_zero hg hP hh (hu.sub hv)
  intro w hw
  have hs : P.SmoothSection 0 (u-v) := hu.sub hv
  change l2Pairing g h (u-v) w = 0
  apply add_right_cancel (b := l2Pairing g h v w)
  rw [zero_add, ← l2Pairing_add_left hg hP hh hs hv (hw.of_le le_top), sub_add_cancel]
  exact DFunLike.congr_fun eq ⟨w, hw.sob hP⟩

end

/-! ## Product Laplacian (not necessarily self-adjoint) -/

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem sobolevLaplacian_val_gen (hD : FirstOrder P Q D σ) (hD' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {m : ℕ} [HighOrder m] (t : ℝ) (u : P.SobolevSections (m+2)) :
    (sobolevLaplacian m P Q D D' t u).val = D' (D u) + t • u.val := by
  change (sobolevOperator m Q P D' (sobolevOperator _ P Q D u)).val + t • (P.lower _ m u).val = _
  rw [sobolevOperator_val hD' hQ hP, sobolevOperator_val hD hP hQ,
    Bundle.lower_val hP (by omega)]

section
include hA

omit [DimensionLEFour E] [LocallyCompactSpace X] in
theorem energy_aux (t : ℝ) {u v : X → V} {w : X → W}
    (hu : P.SmoothSection 1 u) (hv : P.SmoothSection 1 v)
    (hw : Q.SmoothSection 1 w) :
    l2Pairing g h u (D' w + t • v) = l2Pairing g k (D u) w + t * l2Pairing g h u v := by
  have hu0 := hu.of_le bot_le
  have hv0 := hv.of_le bot_le
  have hs : P.SmoothSection 0 (t • v) := hv0.const_smul t
  rw [l2Pairing_add_right hA.hg hA.hP hA.hh hu0 (continuous_section_apply hA.op' hA.hQ hw) hs,
      l2Pairing_smul_right, hA.l2Pairing_eq hu hw]

end

section

open Filter

omit [MeasurableSpace X] [BorelSpace X] in
theorem mass_surj (hD : FirstOrder P Q D σ) (hD' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0)
    (m : ℕ) [HighOrder m] :
    ∀ᶠ t in atTop, Surjective (sobolevLaplacian m P Q D D' t) := by
  refine (mass_surjective m hD hD' hP hQ hs).mono ?_
  intro t ht
  have he : sobolevLaplacian m P Q D D' t =
      t • P.lower (m+2) m + (sobolevOperator m Q P D').comp (sobolevOperator (m+1) P Q D) :=
    add_comm ..
  rw [he]
  exact ht

section

variable {B : (X → V) → X → W} {B' : (X → W) → X → V}
  {τ : X → (E →L[ℝ] ℝ) → V → W} {τ' : X → (E →L[ℝ] ℝ) → W → V}
  (a : Adjoint g P Q h k D σ B' τ')
  (b : Adjoint g P Q h k B τ D' σ')

include a b

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] in
theorem transpose_param
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0)
    (x : X) (ξ : E →L[ℝ] ℝ) (v : V) (t : ℝ) (ht : 0 ≤ t)
    (hcond : 0 < t ∨ ξ ≠ 0)
    (heq : t • v = τ' x ξ (τ x ξ v)) : v = 0 := by
  refine transpose_ker (gram a.hh x)
    (fun u => t • u - σ' x ξ (σ x ξ u))
    (fun u => t • u - τ' x ξ (τ x ξ u)) ?_ ?_ v (sub_eq_zero.mpr heq)
  · intro u z
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply]
    rw [b.symm.symbol, a.symbol, neg_neg]
  · exact fun u hu => hs x ξ u t ht hcond (sub_eq_zero.mp hu)

omit [DimensionLEFour E] [LocallyCompactSpace X] in
theorem transpose_l2Pairing (t : ℝ) {u v : X → V}
    (hu : P.SmoothSection 1 u) (hdu : Q.SmoothSection 1 (D u)) (hv : P.SmoothSection 1 v) (hbv : Q.SmoothSection 1 (B v)) :
    l2Pairing g h u (B' (B v) + t • v) = l2Pairing g h v (D' (D u) + t • u) := by
  rw [energy_aux a t hu hv hbv, energy_aux b t hv hu hdu,
      l2Pairing_comm g a.hk, l2Pairing_comm g a.hh]

/-- Surjectivity of the transpose Laplacian implies injectivity. -/
theorem transpose_injective (m : ℕ) [HighOrder m] (t : ℝ)
    (hs : Surjective (sobolevLaplacian m P Q B B' t)) :
    Injective (sobolevLaplacian m P Q D D' t) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  apply HilbertSections.val_injective
  have hu0 := cont0 a.hP u
  apply eq_zero_of_l2Pairing_eq_zero a.hg a.hP a.hh hu0
  intro w hw
  obtain ⟨v, hv⟩ := hs ⟨w, hw.sob a.hP⟩
  have he : B' (B v) + t • v.val = w := by
    rw [← sobolevLaplacian_val_gen b.op a.op' a.hP a.hQ, hv]
  rw [← he, transpose_l2Pairing a b t
      (cont1 a.hP u) (c1_section_apply a.op a.hP (cont2 a.hP u))
      (cont1 a.hP v) (c1_section_apply b.op a.hP (cont2 a.hP v)),
      ← sobolevLaplacian_val_gen a.op b.op' a.hP a.hQ, hu]
  exact l2Pairing_zero_right ..

end

public theorem lap_fredholm (hD : FirstOrder P Q D σ) (hD' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0)
    (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).IsFredholm ∧ (sobolevLaplacian m P Q D D' t).index = 0 := by
  -- A large mass makes both Laplacians surjective.
  obtain ⟨g, h, k, B', τ', a⟩ := hD.exists_adjoint hP hQ
  have b' := hD'.adjoint a.hg hQ hP a.hk a.hh
  have b := b'.symm
  have h1 := mass_surj hD hD' hP hQ hs m
  have h2 := mass_surj b.op a.op' hP hQ (transpose_param a b hs) m
  obtain ⟨s, hs, hs'⟩ := (h1.and h2).exists
  have hb : Bijective (sobolevLaplacian m P Q D D' s) := ⟨transpose_injective a b m s hs', hs⟩
  -- Now our Laplacian is a compact perturbation of an isomorphism.
  have hc : IsCompactOperator (sobolevLaplacian m P Q D D' t - sobolevLaplacian m P Q D D' s :
      P.SobolevSections (m+2) →L[ℝ] P.SobolevSections m) := by
    unfold sobolevLaplacian
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact (Bundle.compact_lower hP (by omega : m < m+2)).smul (t-s)
  have hf := ContinuousLinearMap.isFredholm_of_bijective hb
  exact ⟨hf.of_compact_sub hc, (hf.index_eq_of_compact_sub hc).trans
    (ContinuousLinearMap.index_of_bijective hb)⟩

end

/-! ## Self-adjoint Laplacian -/

section
include hA

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem sobolevLaplacian_val {m : ℕ} [HighOrder m] (t : ℝ) (u : P.SobolevSections (m+2)) :
    (sobolevLaplacian m P Q D D' t u).val = D' (D u) + t • u.val :=
  sobolevLaplacian_val_gen hA.op hA.op' hA.hP hA.hQ t u

omit [DimensionLEFour E] [LocallyCompactSpace X] in
theorem symmetry (t : ℝ) {u v : X → V} :
    P.SmoothSection 1 u → Q.SmoothSection 1 (D u) → P.SmoothSection 1 v → Q.SmoothSection 1 (D v) →
    l2Pairing g h u (D' (D v) + t • v) = l2Pairing g h v (D' (D u) + t • u) :=
  transpose_l2Pairing hA hA t

omit [DimensionLEFour E] [LocallyCompactSpace X] in
theorem kernel_nonneg {t : ℝ} (ht : 0 ≤ t) {u : X → V} (hu : P.SmoothSection 2 u)
    (hz : D' (D u) + t • u = 0) : D u = 0 ∧ (0 < t → u = 0) := by
  have hu1 : P.SmoothSection 1 u := hu.of_le (by decide)
  have hdu := c1_section_apply hA.op hA.hP hu
  have hu0 : P.SmoothSection 0 u := hu.of_le bot_le
  have hdu0 : Q.SmoothSection 0 (D u) := hdu.of_le bot_le
  have e := energy_aux hA t hu1 hu1 hdu
  rw [hz, l2Pairing_zero_right] at e
  have hu' := l2Pairing_self_nonneg hA.hg hA.hP hA.hh hu0
  have hdu' := l2Pairing_self_nonneg hA.hg hA.hQ hA.hk hdu0
  constructor
  · by_contra h
    have := l2Pairing_self_pos hA.hg hA.hQ hA.hk hdu0 h
    exact (add_pos_of_pos_of_nonneg this (mul_nonneg ht hu')).ne e
  · intro ht
    by_contra h
    have := l2Pairing_self_pos hA.hg hA.hP hA.hh hu0 h
    exact (add_pos_of_nonneg_of_pos hdu' (mul_pos ht this)).ne e

theorem lap_injective (m : ℕ) [HighOrder m] {t : ℝ} (ht : 0 < t) :
    Injective (sobolevLaplacian m P Q D D' t) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  apply HilbertSections.val_injective
  have eq := sobolevLaplacian_val hA t u
  rw [hu] at eq
  exact (kernel_nonneg hA ht.le (cont2 hA.hP u) eq.symm).2 ht

include hinj

/-! ## Fredholm alternative -/

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [FiniteDimensional ℝ W] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] in
theorem parameter (x : X) (ξ : E →L[ℝ] ℝ) (v : V) (t : ℝ) (ht : 0 ≤ t)
    (hcond : 0 < t ∨ ξ ≠ 0) (heq : t • v = σ' x ξ (σ x ξ v)) : v = 0 := by
  by_contra hv
  have hpos := (gram hA.hh x).pos hv
  have hk := gram hA.hk x
  have he := hA.symbol x ξ v (σ x ξ v)
  rw [← heq, map_smul, smul_eq_mul] at he
  have hz : σ x ξ v = 0 := by
    by_contra hne
    exact (hk.pos hne).not_ge (he.trans_le (neg_nonpos.mpr (mul_nonneg ht hpos.le)))
  rcases hcond with ht | hn
  · rw [hz, map_zero] at he
    exact (neg_lt_zero.mpr (mul_pos ht hpos)).ne he.symm
  · exact hv (hinj x ξ hn (hz.trans (hA.op.sym_zero_right x ξ).symm))

theorem fredholm (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).IsFredholm ∧ (sobolevLaplacian m P Q D D' t).index = 0 :=
  lap_fredholm hA.op hA.op' hA.hP hA.hQ (parameter hA hinj) m t

public theorem lap_isFredholm (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).IsFredholm :=
  (fredholm hA hinj m t).1

public theorem lap_index (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).index = 0 :=
  (fredholm hA hinj m t).2

public theorem lap_bijective (m : ℕ) [HighOrder m] {t : ℝ} (ht : 0 < t) :
    Bijective (sobolevLaplacian m P Q D D' t) :=
  let hi := lap_injective hA m ht
  let hf := fredholm hA hinj m t
  ⟨hi, (hf.1.injective_iff_surjective hf.2).mp hi⟩

theorem alternative (m : ℕ) [HighOrder m] (t : ℝ) :
    Alternative (sobolevLaplacian m P Q D D' t).toLinearMap (pair hA.hP hA.hg hA.hh m) where
  ker_finiteDimensional := (lap_isFredholm hA hinj m t).ker_finiteDimensional
  coker_finiteDimensional := (lap_isFredholm hA hinj m t).cok_finiteDimensional
  dim := by
    have := lap_index hA hinj m t
    unfold ContinuousLinearMap.index at this
    exact_mod_cast sub_eq_zero.mp this
  injective u v he := by
    apply HilbertSections.val_injective
    exact functional_injective hA.hP hA.hg hA.hh (cont0 hA.hP u) (cont0 hA.hP v) he
  symmetry u v := by
    change l2Pairing g h u (sobolevLaplacian m P Q D D' t v) = l2Pairing g h v (sobolevLaplacian m P Q D D' t u)
    rw [sobolevLaplacian_val hA, sobolevLaplacian_val hA]
    exact symmetry hA t
      (cont1 hA.hP u) (c1_section_apply hA.op hA.hP (cont2 hA.hP u))
      (cont1 hA.hP v) (c1_section_apply hA.op hA.hP (cont2 hA.hP v))

/-! ## Laplacian regularity -/

theorem lap_regularity_aux {m : ℕ} [HighOrder m] {t : ℝ} {u : X → V}
    (hu : P.SmoothSection 1 u) (hdu : Q.SmoothSection 1 (D u))
    (hf : P.SobolevSection m (D' (D u) + t • u)) : P.SobolevSection (m+2) u := by
  let f : P.SobolevSections m := ⟨_, hf⟩
  let w := functional hA.hP hA.hg hA.hh m (hu.of_le bot_le)
  obtain ⟨v, _, hv⟩ := (alternative hA hinj m t).represent (u := w) (f := f) (by
    intro v
    change l2Pairing g h u (sobolevLaplacian m P Q D D' t v) = l2Pairing g h v (D' (D u) + t • u)
    rw [sobolevLaplacian_val hA]
    exact symmetry hA t hu hdu
      (cont1 hA.hP v) (c1_section_apply hA.op hA.hP (cont2 hA.hP v)))
  have he : v.val = u := functional_injective hA.hP hA.hg hA.hh (cont0 hA.hP v) (hu.of_le bot_le) hv
  exact he ▸ v.property

public theorem lap_regularity {m : ℕ} [HighOrder m] {t : ℝ} {u : X → V} (hu : P.SmoothSection 2 u) :
    P.SobolevSection m (D' (D u) + t • u) → P.SobolevSection (m+2) u :=
  lap_regularity_aux hA hinj (hu.of_le (by decide)) (c1_section_apply hA.op hA.hP hu)

public theorem lap_smooth {t : ℝ} {u : X → V} (hu : P.SmoothSection 2 u)
    (hf : P.SmoothSection ⊤ (D' (D u) + t • u)) : P.SmoothSection ⊤ u :=
  smooth_of_all hA.hP fun _ _ => lap_regularity hA hinj hu (hf.sob hA.hP)

theorem lap_ker {m : ℕ} [HighOrder m] {t : ℝ} {v : P.SobolevSections (m+2)} :
    v ∈ (sobolevLaplacian m P Q D D' t).ker ↔ P.SmoothSection ⊤ v ∧ D' (D v) + t • v.val = 0 := by
  constructor
  · intro hv
    change sobolevLaplacian m P Q D D' t v = 0 at hv
    have hz : D' (D v) + t • v.val = 0 := by rw [← sobolevLaplacian_val hA, hv]; rfl
    refine ⟨lap_smooth hA hinj (t := t) (cont2 hA.hP v) ?_, hz⟩
    rw [hz]
    exact Bundle.smoothSection_zero
  · rintro ⟨_, hz⟩
    change sobolevLaplacian m P Q D D' t v = 0
    apply HilbertSections.val_injective
    rw [sobolevLaplacian_val hA]
    exact hz

public theorem lap_mem_range {m : ℕ} [HighOrder m] {t : ℝ} {f : P.SobolevSections m} :
    f ∈ (sobolevLaplacian m P Q D D' t).range ↔
      ∀ v, P.SmoothSection ⊤ v → D' (D v) + t • v = 0 → l2Pairing g h f v = 0 := by
  refine (alternative hA hinj m t).mem_range.trans ?_
  constructor
  · intro h v hv hz
    rw [l2Pairing_comm g hA.hh]
    let u : P.SobolevSections (m+2) := ⟨v, hv.sob hA.hP⟩
    exact h u ((lap_ker hA hinj).2 ⟨hv, hz⟩)
  · intro hf v hv
    obtain ⟨hs, hz⟩ := (lap_ker hA hinj).1 hv
    change l2Pairing g h v f = 0
    rw [l2Pairing_comm g hA.hh]
    exact hf v hs hz

omit hinj [DimensionLEFour E] [LocallyCompactSpace X] in
theorem lap_zero_raw {v : X → V} :
    (P.SmoothSection ⊤ v ∧ D' (D v) + (0 : ℝ) • v = 0) ↔ v ∈ smoothKernel P D := by
  rw [mem_smoothKernel hA.op]
  constructor
  · rintro ⟨hs, hz⟩
    exact ⟨hs, (kernel_nonneg hA le_rfl (hs.of_le le_top) hz).1⟩
  · rintro ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    rw [hz, zero_smul, add_zero]
    funext x
    exact hA.op'.zero x

public theorem lap_mem_ker_zero {m : ℕ} [HighOrder m] {u : P.SobolevSections (m+2)} :
    u ∈ (sobolevLaplacian m P Q D D' 0).ker ↔ u.val ∈ smoothKernel P D :=
  (lap_ker hA hinj).trans (lap_zero_raw hA)

theorem lap_mem_range_zero {m : ℕ} [HighOrder m] {f : P.SobolevSections m} :
    f ∈ (sobolevLaplacian m P Q D D' 0).range ↔ ∀ v ∈ smoothKernel P D, l2Pairing g h f v = 0 := by
  rw [lap_mem_range hA hinj]
  simp_rw [← lap_zero_raw hA, and_imp]

end

/-! ## Kernels -/

section

include hD hP hQ

omit [Boundaryless X] [FiniteDimensional ℝ W] hQ [MeasurableSpace X] [BorelSpace X] in
theorem ker_equiv {m : ℕ} [HighOrder m] {K : Submodule ℝ (P.SobolevSections m)}
    (he : ∀ u, u ∈ K ↔ u.val ∈ smoothKernel P D) :
    Nonempty (K ≃ₗ[ℝ] smoothKernel P D) := by
  let i : K →ₗ[ℝ] smoothKernel P D :=
    { toFun := fun u => ⟨u.val.val, (he _).mp u.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective i ⟨?_, ?_⟩⟩
  · intro u v h
    apply Subtype.ext
    apply HilbertSections.val_injective
    exact congrArg Subtype.val h
  · rintro ⟨u, hu⟩
    let v : P.SobolevSections m := ⟨u, ((mem_smoothKernel hD).1 hu).1.sob hP⟩
    exact ⟨⟨v, (he _).mpr hu⟩, rfl⟩

include hinj

public theorem smoothKernel_finiteDimensional : FiniteDimensional ℝ (smoothKernel P D) := by
  obtain ⟨g, h, k, D', σ', hA⟩ := hD.exists_adjoint hP hQ
  have := (lap_isFredholm hA hinj 16 0).ker_finiteDimensional
  obtain ⟨e⟩ := ker_equiv hD hP (fun _ => lap_mem_ker_zero hA hinj (m := 16))
  exact Module.Finite.equiv e

public theorem regularity {m : ℕ} [HighOrder m] {u : X → V} (hu : P.SmoothSection 1 u)
    (hf : Q.SobolevSection (m+1) (D u)) : P.SobolevSection (m+2) u := by
  obtain ⟨g, h, k, D', σ', hA⟩ := hD.exists_adjoint hP hQ
  let f : Q.SobolevSections (m+1) := ⟨_, hf⟩
  refine lap_regularity_aux hA hinj (t := 0) hu (cont1 hQ f) ?_
  rw [zero_smul, add_zero]
  change P.SobolevSection m (D' f)
  rw [← sobolevOperator_val hA.op' hQ hP]
  exact HilbertSections.property _

public theorem smooth_of {u : X → V} (hu : P.SmoothSection 1 u)
    (hf : Q.SmoothSection ⊤ (D u)) : P.SmoothSection ⊤ u :=
  smooth_of_all hP fun _ _ => regularity hD hP hQ hinj hu (hf.sob hQ)

public theorem mem_ker {m : ℕ} [HighOrder m] {u : P.SobolevSections (m+1)} :
    u ∈ (sobolevOperator m P Q D).ker ↔ u.val ∈ smoothKernel P D := by
  rw [mem_smoothKernel hD]
  change sobolevOperator m P Q D u = 0 ↔ _
  constructor
  · intro hu
    have hz : D u = 0 := by rw [← sobolevOperator_val hD hP hQ, hu]; rfl
    exact ⟨smooth_of hD hP hQ hinj (cont1 hP u) (by rw [hz]; exact Bundle.smoothSection_zero), hz⟩
  · rintro ⟨_, hz⟩
    apply HilbertSections.val_injective
    rw [sobolevOperator_val hD hP hQ]
    exact hz

public theorem ker_finiteDimensional (m : ℕ) [HighOrder m] : FiniteDimensional ℝ
    (sobolevOperator m P Q D).ker := by
  have := smoothKernel_finiteDimensional hD hP hQ hinj
  obtain ⟨e⟩ := ker_equiv hD hP (fun _ => mem_ker hD hP hQ hinj (m := m))
  exact Module.Finite.equiv e.symm

public theorem finrank_ker (m : ℕ) [HighOrder m] :
    finrank ℝ (sobolevOperator m P Q D).ker = finrank ℝ (smoothKernel P D) := by
  obtain ⟨e⟩ := ker_equiv hD hP (fun _ => mem_ker hD hP hQ hinj (m := m))
  exact e.finrank_eq

end

/-! ## Square operators -/

section

include hA hbij

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] in
theorem dual_injective : ∀ x ξ, ξ ≠ 0 → Injective (σ' x ξ) :=
  fun x ξ hξ => ((hA.symbol_bijective_iff x ξ).mp (hbij x ξ hξ)).injective

omit hbij [DimensionLEFour E] [LocallyCompactSpace X] in
theorem orth {u : X → V} (hu : P.SmoothSection 1 u) :
    ∀ v ∈ smoothKernel Q D', l2Pairing g k (D u) v = 0 := by
  intro v hv
  obtain ⟨hs, hz⟩ := (mem_smoothKernel hA.op').1 hv
  rw [hA.l2Pairing_eq hu (hs.of_le le_top), hz, l2Pairing_zero_right]

theorem range (m : ℕ) [HighOrder m] :
    (sobolevOperator m P Q D).range = (sobolevLaplacian m Q P D' D 0).range := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change sobolevOperator m P Q D u ∈ _
    rw [lap_mem_range_zero hA.symm (dual_injective hA hbij), sobolevOperator_val hA.op hA.hP hA.hQ]
    exact orth hA (cont1 hA.hP u)
  · rw [sobolevLaplacian, zero_smul, add_zero]
    rintro _ ⟨u, rfl⟩
    exact ⟨_, rfl⟩

public theorem mem_range {m : ℕ} [HighOrder m] {f : Q.SobolevSections m} :
    f ∈ (sobolevOperator m P Q D).range ↔ ∀ v ∈ smoothKernel Q D', l2Pairing g k f v = 0 := by
  rw [range hA hbij, lap_mem_range_zero hA.symm (dual_injective hA hbij)]

public theorem solvable_iff {f : X → W} (hf : Q.SmoothSection ⊤ f) :
    (∃ u, P.SmoothSection ⊤ u ∧ D u = f) ↔ ∀ v ∈ smoothKernel Q D', l2Pairing g k f v = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact orth hA (hu.of_le le_top)
  · intro h
    let f' : Q.SobolevSections 16 := ⟨f, hf.sob hA.hQ⟩
    obtain ⟨u, hu⟩ := (mem_range hA hbij (f := f')).mpr h
    have he : D u = f := by
      rw [← sobolevOperator_val hA.op hA.hP hA.hQ]
      exact congrArg HilbertSections.val hu
    exact ⟨u, smooth_of hA.op hA.hP hA.hQ
      (fun x ξ hξ => (hbij x ξ hξ).injective) (cont1 hA.hP u) (he ▸ hf), he⟩

public theorem finrank_coker (m : ℕ) [HighOrder m] :
    finrank ℝ (Q.SobolevSections m ⧸ (sobolevOperator m P Q D).range) = finrank ℝ (smoothKernel Q D') := by
  rw [range hA hbij]
  have hi := dual_injective hA hbij
  obtain ⟨e⟩ := ker_equiv hA.op' hA.hQ
    (fun _ => lap_mem_ker_zero hA.symm hi (m := m))
  exact (alternative hA.symm hi m 0).dim.symm.trans e.finrank_eq

public theorem index (m : ℕ) [HighOrder m] :
    (sobolevOperator m P Q D).index =
      (finrank ℝ (smoothKernel P D) : ℤ) - finrank ℝ (smoothKernel Q D') := by
  rw [ContinuousLinearMap.index, finrank_coker hA hbij, finrank_ker hA.op hA.hP hA.hQ
    (fun x ξ hξ => (hbij x ξ hξ).injective)]

end

include hD hP hQ hbij

public theorem isFredholm (m : ℕ) [HighOrder m] : (sobolevOperator m P Q D).IsFredholm := by
  constructor
  · exact ker_finiteDimensional hD hP hQ (fun x ξ hξ => (hbij x ξ hξ).injective) m
  · obtain ⟨g, h, k, D', σ', hA⟩ := hD.exists_adjoint hP hQ
    rw [range hA hbij]
    exact (lap_isFredholm hA.symm (dual_injective hA hbij) m 0).cok_finiteDimensional

public theorem regularity_bijective {m : ℕ} [HighOrder m] {u : X → V} (hu : P.SmoothSection 1 u)
    (hf : Q.SobolevSection m (D u)) : P.SobolevSection (m+1) u := by
  obtain ⟨g, h, k, D', σ', hA⟩ := hD.exists_adjoint hP hQ
  let f : Q.SobolevSections m := ⟨D u, hf⟩
  obtain ⟨v, he⟩ := (mem_range hA hbij (f := f)).mpr (orth hA hu)
  have hv := cont1 hP v
  have he' : D v = D u := by
    rw [← sobolevOperator_val hD hP hQ]
    exact congrArg HilbertSections.val he
  have hz : D (u - v.val) = 0 := by
    funext x
    rw [hD.sub (hu x) (hv x), he', sub_self]
    rfl
  have hs : P.SmoothSection ⊤ (u - v.val) := smooth_of hD hP hQ
    (fun x ξ hξ => (hbij x ξ hξ).injective) (hu.sub hv) (by rw [hz]; exact Bundle.smoothSection_zero)
  let w : P.SobolevSections (m+1) := ⟨u - v.val, hs.sob hP⟩
  have he'' : (w + v).val = u := sub_add_cancel ..
  rw [← he'']
  exact HilbertSections.property _

end Yamabe.Elliptic.Fredholm

end

end OAI
