module

public import OAI.NumberTheory.Langlands.ReductionPack.Weighted
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.FastGL
import OAI.NumberTheory.Langlands.AdelicIwasawaIntegral
import OAI.NumberTheory.Langlands.AdelicScale
import OAI.NumberTheory.Langlands.MGL.Unimodular
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.UnipScale

/-!
# Binary parabolic induction for weighted packing
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ReductionPack

open Analysis.Langlands

open _root_.MeasureTheory Filter _root_.Topology
open MGL

open Measure
open scoped FastGL ENNReal Pointwise

variable {n : ℕ} {F : Type} [Field F] [NumberField F] (s : Blocks n Bool)

local notation "G" => MGL n (Adele F)
public abbrev Levi (A : Type) [CommRing A] := ∀ i, MGL (s.size i) A
local notation "M" => Levi s (Adele F)
local notation "R" => Levi s F
local notation "U" => s.unipotent (Adele F)
local notation "K" => adelK n F


variable (F) in
/-- Every orbit can be moved to a measurable set where, in any UMK
coordinates, the modulus character is bounded below. Also, on the resulting
half-space in M, the density times small exponential determinant weight
offers decay in both Levi coordinates. -/
@[expose] public def Balanced : Prop :=
  ∃ A : Set G, MeasurableSet A ∧ (∀ x : G, ∃ γ, rat γ * x ∈ A) ∧
    ∃ c : ℝ,
      (∀ (u : U) (m : M) (k : K), u.val * s.block m * k.val ∈ A →
        c ≤ Real.log (s.delta m)) ∧
      ∀ p : ℝ, 0 < p → ∃ (r d : ℝ), 0 < r ∧ ∀ m : M, c ≤ Real.log (s.delta m) →
        -Real.log (s.delta m) - p * |(logDet (s.block m)).toAdd| ≤
          d - r * (|(logDet (m false)).toAdd| + |(logDet (m true)).toAdd|)

def mrat (γ : R) : M := fun i => rat (γ i)

lemma block_mrat (γ : R) : rat (s.block γ) = s.block (mrat s γ) :=
  s.map_block _ _

lemma delta_mrat (γ : R) : s.delta (mrat s γ) = 1 := by
  simp [Blocks.delta_apply, mrat, detNorm_rat]

local notation "D" => s.unipotent F

def incl (p : (R) × (D)) : MGL n F := s.block p.1 * p.2.val


omit [NumberField F] in
lemma incl_injective : Function.Injective (incl (F := F) s) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  let j (u : D) : s.parabolic F := ⟨_, s.unipotent_le_parabolic u.property⟩
  have hz (u : D) : s.proj (j u) = 1 := (s.mem_unipotent_iff_proj _).mp u.property
  have e := congrArg s.proj (show s.blockP a * j u = s.blockP b * j v from Subtype.ext h)
  simp only [map_mul, s.proj_blockP, hz, mul_one] at e
  subst b
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))

def act (γ : R) : U → U := s.unipotentConj (s.blockP (mrat s γ))

lemma mp_act (γ : R) : MeasurePreserving (act s γ) haar haar := by
  have h := s.jacobian_unipotentConj_block haar (mrat s γ)
  rw [delta_mrat] at h
  exact ⟨h.emb.measurable, by simpa [act] using h.smul_map⟩

local notation "Y" => (M) × (U)

def move (p : (R) × (D)) (y : Y) : Y :=
  (mrat s p.1 * y.1, act s p.1 (s.unipotentRat F p.2 * y.2))

def point (k : K) (y : Y) := y.2.val * s.block y.1 * k.val

lemma point_move (k : K) (p : (R) × (D)) (y : Y) :
    point s k (move s p y) = rat (incl s p) * point s k y := by
  simp only [point, move, act, incl, map_mul, block_mrat, s.coe_unipotentConj,
    s.coe_blockP, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
  rfl


lemma continuous_point (k : K) : Continuous (point s k) :=
  ((continuous_subtype_val.comp continuous_snd).mul (s.continuous_block.comp continuous_fst)).mul
    continuous_const

def density (y : Y) := ENNReal.ofReal (s.delta y.1)⁻¹

lemma measurable_density : Measurable (density (F := F) s) :=
  ((s.continuous_delta.measurable.comp measurable_fst).inv).ennreal_ofReal

lemma density_move (p : (R) × (D)) (y : Y) : density s (move s p y) = density s y := by
  simp only [density, move, map_mul, delta_mrat, one_mul]

lemma integral (dm : Measure (M)) [IsHaarMeasure dm] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂adelHaar n F =
        c * ∫⁻ k, ∫⁻ y, density s y * f (point s k y) ∂(dm.prod haar) ∂haar := by
  obtain ⟨c, h⟩ := s.exists_uak_adel haar dm haar (adelHaar n F)
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  rw [h.lintegral hf]
  congr 1
  refine lintegral_congr fun k => ?_
  have : LocallyCompactSpace (U) := inferInstance
  have : SecondCountableTopology (G) := inferInstance
  have : SecondCountableTopology (U) :=
    TopologicalSpace.Subtype.secondCountableTopology (↑(U) : Set (G))
  have : SigmaCompactSpace (U) := inferInstance
  rw [lintegral_prod]
  · exact lintegral_congr fun a =>
      (lintegral_const_mul' (ENNReal.ofReal (s.delta a)⁻¹) _
        ENNReal.ofReal_ne_top).symm
  exact ((measurable_density s).mul
    (hf.comp (continuous_point s k).measurable)).aemeasurable


lemma u_pack [HaveUnipotentDHaar F] :
    ∃ B : Set (U), IsCompact B ∧
      Pack haar (fun p x => s.unipotentRat F p * x) B (fun _ => 1) := by
  obtain ⟨B, hB, h⟩ := (s.isPeriod_unipotent F).reps
  refine ⟨B, hB, Pack.of_cover (fun _ => measurePreserving_mul_left _ _)
    (fun x => by rw [map_one, one_mul]) (fun _ _ _ => by rw [map_mul, mul_assoc])
    hB.measurableSet (fun x => ?_) Set.Subset.rfl measurable_const ?_⟩
  · obtain ⟨_, ⟨p, rfl⟩, hx⟩ := h x; exact ⟨p, hx⟩
  · rw [setLIntegral_one]; exact hB.measure_lt_top.ne

def join (X : Bool → Type) : (X false × X true) ≃ (∀ i, X i) where
  toFun p := Bool.rec p.1 p.2
  invFun x := (x false, x true)
  left_inv _ := rfl
  right_inv _ := funext fun | false => rfl | true => rfl

lemma packPi {X Γ : Bool → Type} [∀ i, Countable (Γ i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
    [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, SecondCountableTopology (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (μ i)]
    {τ : ∀ i, Γ i → X i → X i} {B : ∀ i, Set (X i)} {w : ∀ i, X i → ℝ≥0∞}

    (h : ∀ i, Pack (μ i) (τ i) (B i) (w i)) :
    ∃ ν : Measure (∀ i, X i), IsHaarMeasure ν ∧
      Pack ν (fun (γ : ∀ i, Γ i) x i => τ i (γ i) (x i)) {x | ∀ i, x i ∈ B i}
        (fun x => w false (x false) * w true (x true)) := by
  have hc : Continuous (join X) :=
    continuous_pi fun | false => continuous_fst | true => continuous_snd
  let e : (X false × X true) ≃ₜ (∀ i, X i) :=
    ⟨join X, hc, (continuous_apply _).prodMk (continuous_apply _)⟩
  let r : (X false × X true) →* (∀ i, X i) :=
    ⟨⟨join X, funext fun | false => rfl | true => rfl⟩,
      fun _ _ => funext fun | false => rfl | true => rfl⟩
  refine ⟨_, isHaarMeasure_map ((μ false).prod (μ true)) r hc e.surjective e.map_cocompact.le, ?_⟩
  obtain ⟨C, hC, hp⟩ := (h false).prod (h true)
  refine ⟨_, hC, fun f hf a hb => ?_⟩
  refine (lintegral_map hf hc.measurable).trans_le ?_
  apply hp _ (hf.comp hc.measurable)
  intro x hx
  have hx' : ∀ i, join X x i ∈ B i := fun | false => hx.1 | true => hx.2
  refine le_trans ?_ (hb _ hx')
  rw [← (join Γ).tsum_eq]
  exact le_of_eq (tsum_congr fun _ => congrArg f (funext fun | false => rfl | true => rfl))


lemma finite_block (m : M) :
    MGL.finite (s.block m) = MGL.finite (s.block fun i => (MGL.finite (m i)).val) := by
  refine Subtype.ext (ext_eval fun v => ?_)
  cases v with
  | infinite v =>
    exact (mem_finGL.mp (MGL.finite _).property v).trans
      (mem_finGL.mp (MGL.finite _).property v).symm
  | finite v => simp only [eval_finite, s.eval_block]

lemma finite_point {B : ∀ i, Set (FinGL (s.size i) F)}
    (hB : ∀ i, IsCompact (B i)) {T : Set (U)} (hT : IsCompact T) :
    ∃ L, IsCompact L ∧ ∀ (k : K) (m : M), (∀ i, MGL.finite (m i) ∈ B i) →
      ∀ u ∈ T, MGL.finite (point s k (m,u)) ∈ L := by
  let f (m : ∀ i, FinGL (s.size i) F) := MGL.finite (s.block fun i => (m i).val)
  have hf : Continuous f := continuous_finite.comp (s.continuous_block.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))
  refine ⟨_, ((hT.image (continuous_finite.comp continuous_subtype_val)).mul
    ((isCompact_univ_pi hB).image hf)).mul ((isCompact_adelK n F).image continuous_finite),
    fun k m hm u hu => ?_⟩
  dsimp only [point]
  rw [map_mul, map_mul, finite_block]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul ⟨_, hu, rfl⟩ ⟨_, Set.mem_univ_pi.mpr hm, rfl⟩)
    ⟨_, k.property, rfl⟩


lemma det_point (k : K) (m : M) (u : U) :
    logDet (point s k (m,u)) = logDet (s.block m) := by
  have hu : logDet u.val = 1 := by
    change logEquiv (Idele.modulus F (MGL.det u.val)) = 1
    rw [s.det_of_mem_unipotent u.property, map_one, map_one]
  rw [point, map_mul, map_mul, hu, one_mul,
    logDet_eq_one.mpr (detNorm_of_mem_adelK k.property), mul_one]

lemma height_point (k : K) (m : M) (u : U) :
    Real.log (height (point s k (m,u))) ≤ Real.log (height u.val) +
      (Real.log (height (m false)) + Real.log (height (m true))) := by
  rw [point, height_mul_of_mem_adelK _ k.property]
  refine (log_height_mul ..).trans (add_le_add le_rfl ?_)
  rw [← Real.log_mul (height_pos _).ne' (height_pos _).ne']
  apply Real.log_le_log (height_pos _)
  simpa [mul_comm] using s.height_block_le m

lemma compare (k : K) (m : M) (u : U) {p r d Z q : ℝ} {b : Bool → ℝ}
    (hq : 0 < q) (hb : ∀ i, q ≤ b i) (hD : Real.log (height u.val) ≤ Z)
    (h : -Real.log (s.delta m) - p * |(logDet (s.block m)).toAdd| ≤
      d - r * (|(logDet (m false)).toAdd| + |(logDet (m true)).toAdd|)) :
    density s (m,u) * weight p q (point s k (m,u)) ≤
      weight r (b false) (m false) * weight r (b true) (m true) * ee (d + q * Z) := by

  have hd : density s (m,u) = ee (-Real.log (s.delta m)) := by
    rw [ee, Real.exp_neg, Real.exp_log (s.delta_pos m)]
    rfl
  have hl (i) := mul_le_mul_of_nonneg_right (hb i) (log_height_nonneg (m i))
  simp only [hd, weight, det_point, ← ee_add]
  apply ee_mono
  have ht := mul_le_mul_of_nonneg_left
    ((height_point s k m u).trans (add_le_add hD le_rfl)) hq.le
  linarith only [ht, h, hl true, hl false]


public theorem step [HaveUnipotentDHaar F]
    (hs : Balanced F s) (hi : ∀ i, Strong (s.size i) F) : Strong n F := by
  intro p hp
  obtain ⟨A, hA, hcov, c, hends, h⟩ := hs
  obtain ⟨r, d, hr, h⟩ := h p hp
  choose B b hB hb hi using fun i => hi i r hr
  obtain ⟨dm, hdm, hpM⟩ := packPi _ hi
  obtain ⟨T, hT, hpU⟩ := u_pack (F := F) s
  obtain ⟨L, hL, hg⟩ := finite_point s hB hT
  let q := min (b false) (b true)
  have hq : 0 < q := lt_min (hb _) (hb _)
  have hqb (i) : q ≤ b i := by cases i; exact min_le_left ..; exact min_le_right ..
  refine ⟨L, q, hL, hq, ?_⟩

  let S := {m : M | ∀ i, MGL.finite (m i) ∈ B i} ×ˢ T
  let v (y : Y) :=
    weight r (b false) (y.1 false) * weight r (b true) (y.1 true) * 1
  have hp' : Pack (dm.prod haar) (move s) S v :=
    hpM.skew hpU (mp_act s)
  obtain ⟨_, hc, hint⟩ := integral s dm

  refine Pack.transfer (fun _ => measurePreserving_mul_left _ _)
    (fun x => by rw [map_one, one_mul]) (fun _ _ _ => by rw [map_mul, mul_assoc])
    hA hcov haar hp' (point s) (fun k => (continuous_point s k).measurable)
    (incl s) (incl_injective s) (point_move s)
    (measurable_density s) (density_move s) hc hint ?_
  obtain ⟨Z, hZ⟩ := (hT.image (continuous_log_height.comp continuous_subtype_val)).bddAbove
  refine ⟨ee (d + q * Z), ENNReal.ofReal_ne_top, ?_⟩
  rintro k ⟨m,u⟩ ⟨hm,hu⟩ ⟨a, ha⟩
  refine ⟨hg k m hm u hu, ?_⟩
  have hz := hends _ (mrat s a.1 * m) k ha
  rw [map_mul, delta_mrat, one_mul] at hz
  simp only [v, mul_one]
  exact compare s k m u hq hqb (hZ (Set.mem_image_of_mem _ hu)) (h m hz)

end OAI.NumberTheory.Langlands.ReductionPack
