module

public import OAI.NumberTheory.Langlands.Iw2.Separation
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit
public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
import OAI.NumberTheory.Langlands.ArchGL.Split
import OAI.NumberTheory.Langlands.RatComp
import OAI.NumberTheory.Langlands.HilbDual.DetTwist
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.Iw2.Corridor
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.NumberTheory.Langlands.Unimodular
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Transfer of Iwahori gap and discrete series test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.St

open Analysis.Langlands Langlands

open Langlands.Iw2 Langlands.MGL _root_.NumberField Langlands.NumberField _root_.MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable (p : FinPlace ℚ) (w : InfinitePlace ℚ)

/-- The action of one local factor on the global representation. -/
abbrev atPlace (v : Place ℚ) (π : UCusp ℚ 2) : HilbRep (MGL 2 v.Comp) :=
  π.rep.comp (single v) (continuous_single v)

/-- Inputs on relation between cusps and their local components. -/
structure LocProps : Prop where
  separates (v : Place ℚ) (π : UCusp ℚ 2) (x : π.rep) (h : x ≠ 0) :
    ∃ L : π.rep →L[ℂ] (π.loc v).rep,
      (atPlace v π).Intertwines (π.loc v).rep L ∧ L x ≠ 0
  twist (π : UCusp ℚ 2) (χ : HeckeChar ℚ) (hu : χ.IsUnitary) (v : Place ℚ) :
    (π.twist χ hu).loc v = (π.loc v).detTwist _ (hu.localComponent v)
  toIrr (p : FinPlace ℚ) (σ : HilbDual (MGL 2 p.Comp)) (χ : LocalChar p.Comp) (hu : χ.IsUnitary) :
    (σ.detTwist χ hu).toIrr = σ.toIrr.twist χ
  central (π : UCusp ℚ 2) (v : Place ℚ) :
    (π.loc v).central = π.central.localComponent v
  irrCentral (p : FinPlace ℚ) (σ : HilbDual (MGL 2 p.Comp)) :
    σ.toIrr.central = σ.central
  torsion (χ : HeckeChar ℚ) (hc : χ.param = 0) :
    ∃ m : ℕ, 0 < m ∧ χ ^ m = 1

attribute [local instance] residues

/-- Nonzero integrated coefficient transfers along a separating
family of continuous intertwiners. -/
private lemma pass_integral {G H : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {j : H → G} (hj : Continuous j) (σ τ : HilbRep G)
    (hu : σ.Unitary) (x : σ) (ν : Measure H) (h : H → ℂ) (hi : Integrable h ν)
    (hsep : ∀ y : σ, y ≠ 0 → ∃ L : σ →L[ℂ] τ, σ.Intertwines τ L ∧ L y ≠ 0)
    (hx : ∫ t, h t * ⟪x, σ.ρ (j t) x⟫_ℂ ∂ν ≠ 0) :
    ∃ v w : τ, ∫ t, h t * ⟪w, τ.ρ (j t) v⟫_ℂ ∂ν ≠ 0 := by
  let f t := h t • σ.ρ (j t) x
  have hf : Integrable f ν := by
    apply (hi.norm.mul_const ‖x‖).mono'
      (hi.aestronglyMeasurable.smul ((σ.continuous_ρ x).comp hj).aestronglyMeasurable)
    filter_upwards with t
    simp [norm_smul, hu _]
  have hn : ∫ t, f t ∂ν ≠ 0 := by
    intro he
    have := integral_inner (𝕜 := ℂ) hf x
    rw [he] at this
    exact hx (by simpa [f, inner_smul_right] using this)
  obtain ⟨L, hL, hy⟩ := hsep _ hn
  rw [← L.integral_comp_comm hf] at hy
  let w := ∫ t, L (f t) ∂ν
  refine ⟨L x, w, ?_⟩
  have hw : ⟪w, w⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp hy
  convert hw using 1
  simpa [w, f, hL _ _, inner_smul_right] using integral_inner (𝕜 := ℂ) (L.integrable_comp hf) w

private lemma run
    (lm : LimitMult)
    (μ : Measure (MGL 2 p.Comp)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (shell w)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (g h : shell w → ℂ) (cg : Continuous g) (kg : HasCompactSupport g)
    (hi : Integrable h ν)
    (hn : ∫ t, h t * (∫ y, conj (g y) * g (y * t) ∂ν) ∂ν ≠ 0) :
    ∃ (π : UCusp ℚ 2) (x : π.rep), π.Centered ∧ ¬Quad (atPlace p π).rep ∧
      ∫ t, h t * ⟪x, (atPlace w π).ρ t.val x⟫_ℂ ∂ν ≠ 0 := by
  let b t := ∫ y, conj (g y) * g (y * t) ∂ν
  let m := ∫ y, ‖g y‖ ^ 2 ∂ν
  have hb : b 1 = (m : ℂ) := by
    unfold m
    rw [← integral_complex_ofReal]
    simp [b, Complex.conj_mul']
  obtain ⟨C, hC, N, key⟩ := separation p.Comp m (g := b) hi hn
  obtain ⟨f, cf, kf, hf, hp, ht⟩ := corridor μ N
  let D := insert (t p.Comp) (maxK 2 p.Comp : Set _)
  have hD : IsCompact D := (isCompact_maxK _ _).insert _
  obtain ⟨ι, π, x, hc, hsum⟩ := lm p w μ ν f g cf kf cg kg _ (hD.prod (hC.insert 1))
  let a s := ∫ y, conj (f y) * f (y * s) ∂μ
  let φ s i := ⟪x i, (atPlace p (π i)).ρ s (x i)⟫_ℂ
  have hs s (hs : s ∈ D) : HasSum (φ s) (a s * m) := by
    rw [← hb]
    simpa [b] using! hsum s 1 ⟨hs, Set.mem_insert ..⟩
  have test : CorrTests p.Comp (fun i => atPlace p (π i)) x N m := by
    constructor
    · intro i
      exact (π i).unitary.comp _ _
    · intro s h
      have e : a s = 1 := hf _ h
      simpa only [e, one_mul] using hs _ (.inr (I_le _ h))
    · have e := hs _ (Set.mem_insert ..)
      unfold a at e
      rwa [ht] at e
    · have e := hasSum_sum (s := Finset.univ) (f := fun z => φ (coset z))
        (fun z _ => hs _ (.inr (coset_mem z)))
      unfold a at e
      rwa [← Finset.sum_mul, hp, zero_mul] at e
  let F i (s : shell w) := ⟪x i, (atPlace w (π i)).ρ s.val (x i)⟫_ℂ
  have cf' i : Continuous (F i) :=
    continuous_const.inner ((HilbRep.continuous_ρ _ _).comp continuous_subtype_val)
  have bound i s : ‖F i s‖ ≤ ‖x i‖ ^ 2 := by
    apply (norm_inner_le_norm ..).trans
    rw [sq, (π i).unitary.comp _ _]
  have hf' s (hs : s ∈ C) : HasSum (fun i => F i s) (b s) := by
    simpa only [map_one, one_mul, hf 1 (I _).one_mem] using!
      hsum 1 s ⟨.inr (maxK _ _).one_mem, .inr hs⟩
  obtain ⟨i, hq, ne⟩ := key ι (fun i => atPlace p (π i)) x test F cf' bound hf'
  exact ⟨π i, x i, hc i, hq, ne⟩

lemma LocProps.finite_central (h : LocProps) (π : UCusp ℚ 2) (hc : π.Centered) (v : Place ℚ) :
    ∃ m : ℕ, 0 < m ∧ (π.loc v).central ^ m = 1 := by
  obtain ⟨m, hm, hm'⟩ := h.torsion _ (π.centered_iff.mp hc)
  exact ⟨m, hm, by
    rw [h.central, ← HeckeChar.localComponent_pow, hm', HeckeChar.localComponent_one]⟩

private lemma loc_arch (h : LocProps) (π : UCusp ℚ 2) (hc : π.Centered) (z : w.Compˣ) :
    (π.loc w).central (z ^ 2) = 1 := by
  obtain ⟨m, hm, e⟩ := h.finite_central π hc w
  let r := w.ratCompEquiv (z : w.Comp)
  let y := w.ratCompEquiv.symm ((r ^ 2) ^ (m⁻¹ : ℝ))
  have hy : y ^ m = (z : w.Comp) ^ 2 := by
    rw [← map_pow, Real.rpow_inv_natCast_pow (sq_nonneg _) hm.ne', map_pow]
    simp [r]
  have hy' : y ≠ 0 := by
    intro hz
    rw [hz, zero_pow hm.ne'] at hy
    exact pow_ne_zero 2 z.ne_zero hy.symm
  rw [show z ^ 2 = (Units.mk0 y hy') ^ m from Units.ext hy.symm, map_pow,
    ← ContinuousMonoidHom.pow_apply, e]
  rfl

/-- A cusp passing the two local tests. -/
theorem transfer [ArchGL.Isolate] (lm : LimitMult) (h : LocProps) :
    ∃ π : UCusp ℚ 2, π.Centered ∧ ¬Quad (π.loc p).rep.rep ∧
      ∀ u : InfinitePlace ℚ, (π.loc u).WeightThree := by
  let w : InfinitePlace ℚ := default
  let μ : Measure (MGL 2 p.Comp) := Measure.haar
  let ν : Measure (shell w) := Measure.haar
  have : μ.IsMulRightInvariant := Unimodular.right μ
  have : Unimodular (shell w) := ArchGL.detShell.unimodular ..
  have : ν.IsMulRightInvariant := Unimodular.right ν
  have hd : absDegree w.Comp = 1 := by
    rw [InfinitePlace.absDegree_comp]
    simpa [w] using InfinitePlace.sum_mult_eq (K := ℚ)
  obtain ⟨g, k, cg, kg, -, hi, hn, gap⟩ := ArchGL.Isolate.gap hd ν
  obtain ⟨π, x, hc, hq, hx⟩ := run p w lm μ ν g k cg kg hi hn
  refine ⟨π, hc, fun eq => hq (eq.of_separating ?_), fun u => ?_⟩
  · intro v hv
    obtain ⟨L, hl, hv⟩ := h.separates p π _ hv
    exact ⟨L.toLinearMap, hl, hv⟩
  · obtain ⟨v, z, hz⟩ := pass_integral continuous_subtype_val (atPlace w π) _
      (π.unitary.comp _ _) x ν k hi (h.separates w π) hx
    rw [Subsingleton.elim u w]
    exact gap _ (loc_arch w h π hc) v z hz

private lemma centered_of_loc_inf (h : LocProps) (π π' : UCusp ℚ 2)
    (hc : π.Centered) (e : ∀ w : InfinitePlace ℚ, π'.loc w = π.loc w) :
    π'.Centered := by
  rw [π'.centered_iff, ← π.centered_iff.mp hc]
  apply cpowHom_injective
  refine ContinuousMonoidHom.ext fun t => ?_
  rw [← HeckeChar.apply_split, ← HeckeChar.apply_split, ← IdeleClass.mk_split,
    ← HeckeChar.onIdele_apply, ← HeckeChar.onIdele_apply, Idele.split_apply',
    Idele.archScalar_apply, map_prod, map_prod]
  exact Finset.prod_congr rfl fun w _ => by
    rw [HeckeChar.onIdele_single, HeckeChar.onIdele_single,
        ← h.central, ← h.central, e]

/-- Local gap statement. -/
def LocalGap (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] : Prop :=
  ∀ (σ : HilbDual (MGL 2 K)), σ.toIrr.Tempered → ¬ Quad σ.rep.rep →
    ∃ χ : LocalChar K, χ.IsUnitary ∧ σ.toIrr.central = χ ^ 2 ∧ σ.toIrr.twist χ⁻¹ = BZ.st₂ K

variable [ArchGL.Isolate] (lm : LimitMult) (h : LocProps)
    (gap : ∀ p : FinPlace ℚ, LocalGap p.Comp)
    (temp : ∀ (π : UCusp ℚ 2) (p : FinPlace ℚ), (π.loc p).toIrr.Tempered)
    (hr : RatCharacterExtension)

include lm h gap temp hr

private lemma untwisted :
    ∃ π : UCusp ℚ 2, π.Centered ∧
      (π.loc p).toIrr = BZ.st₂ p.Comp ∧ ∀ w : InfinitePlace ℚ, (π.loc w).WeightThree := by
  obtain ⟨π, hc, hq, hw⟩ := transfer p lm h
  obtain ⟨χ, hu, cen, st⟩ := gap p _ (temp π p) hq
  obtain ⟨m, hm, e⟩ := h.finite_central π hc p
  have ht : χ⁻¹ ^ (2 * m) = 1 := by
    rw [inv_pow, pow_mul, ← cen, h.irrCentral, e, inv_one]
  obtain ⟨ψ, hψ, hp, hinf⟩ := hr p χ⁻¹ hu.inv ⟨_, by positivity, ht⟩
  have he (w : InfinitePlace ℚ) : (π.twist ψ hψ).loc w = π.loc w := by
    simpa [h.twist, hinf w] using (π.loc w).detTwist_one
  refine ⟨_, centered_of_loc_inf h _ _ hc he, ?_, fun w => (he w).symm ▸ hw w⟩
  rw [h.twist, h.toIrr, hp, st]

theorem exists_of_gap (he : CharacterExtension ℚ) : StExists where
  untwisted p := untwisted p lm h gap temp hr
  twisted p χ hu := by
    obtain ⟨π, -, hp, -⟩ := untwisted p lm h gap temp hr
    obtain ⟨ψ, hψ, hχ, -⟩ := he.single p χ hu
    exact ⟨π.twist ψ hψ, by rw [h.twist, h.toIrr, hχ, hp]⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.St
