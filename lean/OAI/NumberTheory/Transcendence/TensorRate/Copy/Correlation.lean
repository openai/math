module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.PositiveCone
import OAI.NumberTheory.Transcendence.TensorRate.Blocks
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Simultaneous pricing by probability measures

Extend a positive functional on constant functions and apply the Riesz representation theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open MeasureTheory Finset
open scoped Classical

section

variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y,ℝ))
    (cone_pos : ∀ f : C(Y,ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)

include cone_pos cone_some

variable [CompactSpace Y]

private lemma extend :
    ∃ F : C(Y,ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y,_⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y,ℝ) := {
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c),h.2⟩
  · rintro ⟨f,m⟩ h
    obtain ⟨z,h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported

private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F,c,p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y,ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f,.of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]

end

variable {K E : Type} [RCLike K]

section
variable {s : Finset E} (hs : s.Nonempty)
    {A : Type} [Fintype A] [Nonempty A] (r : Finset A)

private def clip (i : (oneLabel s hs A).Index) : K :=
  if ∀ a, i () a ∈ r then (oneLabel s hs A).Y K i else 0

private lemma clipped (i : (oneLabel s hs A).Index) :
    (clip hs r i : K) =
      if ∃ x : r, (show (oneLabel s hs A).Index from fun _ _ => x.val) = i then 1 else 0 := by
  rw [clip,Bundle.Y_apply]
  let a : s := Classical.choice hs.to_subtype
  split_ifs <;> try rfl
  · rename_i h g p
    exact (p ⟨⟨i () a,h a⟩, funext fun | () => funext fun c => g () a c⟩).elim
  · rename_i g p
    obtain ⟨x,rfl⟩ := p
    exact (g (fun _ _ _ => rfl)).elim
  · rename_i g p
    obtain ⟨x,rfl⟩ := p
    exact (g fun _ => x.prop).elim

private lemma clip_energy :
    fro (clip (K := K) hs r) ^ 2 = r.card := by
  let k (x : r) : (oneLabel s hs A).Index := fun _ _ => x.val
  have inj : Function.Injective k := fun x y e =>
    Subtype.ext (congrFun (congrFun e ()) (Classical.choice hs.to_subtype))
  rw [fro_sq]
  have cell (i) : ‖(clip hs r i : K)‖ ^ 2 = if i ∈ univ.image k then (1:ℝ) else 0 := by
    rw [clipped]
    split
    · rename_i h
      obtain ⟨x,rfl⟩ := h
      rw [ite_eq_left]
      · simp
      · exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
    · rename_i h
      rw [ite_eq_right]
      · simp
      · intro he
        obtain ⟨x,-,rfl⟩ := mem_image.mp he
        exact h ⟨x,rfl⟩
  simp_rw [cell]
  rw [sum_boole,filter_mem_eq_inter,univ_inter,card_image_of_injective _ inj,
    card_univ,Fintype.card_coe]

open scoped ComplexConjugate

private lemma clip_cos (hr : r.Nonempty) :
    let g := cosine (clip hs r) ((oneLabel s hs A).Y K)
    0 < g ∧ g ^ 2 = r.card / (Fintype.card A : ℝ) := by
  let b := oneLabel s hs A
  let x := clip (K:=K) hs r
  have h : fro (b.Y K)^2 = Fintype.card A := by
    rw [show b.Y K = clip hs univ from funext fun _ => (ite_eq_left (fun _ => mem_univ _)).symm,
      clip_energy,card_univ]
  have hx : fro x ^ 2 = r.card := clip_energy ..
  have dot : ∑ᶠ i, conj (x i) * b.Y K i = r.card := by
    have eq : (↑r.card : K) = (↑(∑ i, ‖x i‖^2) : K) := by rw [← fro_sq,hx]; simp
    rw [eq, RCLike.ofReal_sum, finsum_eq_sum_of_fintype]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [x,b]
    rw [clip, Bundle.Y_apply]
    split_ifs <;> simp
  change 0 < cosine x (b.Y K) ∧ _
  have hy := fro_pos (b.Y_ne K)
  have hr' : 0 < (r.card : ℝ) := by positivity
  have hx' : 0 < fro x := by nlinarith [fro_nonneg x]
  rw [cosine,dot,RCLike.norm_natCast]
  constructor
  · positivity
  · rw [div_pow, mul_pow, hx,h]
    field_simp

private lemma clip_price [Nonempty r] (p : Price K E) :
    p (tensorObj (oneLabel s hs A).layout (clip hs r)) =
    p (tensorObj (oneLabel s hs r).layout ((oneLabel s hs r).Y K)) := by
  let f (x : (oneLabel s hs r).Index) : (oneLabel s hs A).Index := fun j i => (x j i).val
  apply (fun h => le_antisymm (p.res (tensorClass_eq.mp h).1) (p.res (tensorClass_eq.mp h).2))
  refine tensorClass_embed (e := f) ?_ ?_ ?_ ?_
  · exact fun _ x y h j i e => congrArg Subtype.val (h j i e)
  · intro x y e
    funext j i
    exact Subtype.ext (congrFun (congrFun e j) i)
  · intro x
    rw [clip,ite_eq_left, Bundle.Y_apply,Bundle.Y_apply]
    swap
    · exact fun i => (x () i).prop
    exact if_congr ⟨fun h j i k => Subtype.ext (h j i k),
      fun h j i k => congrArg Subtype.val (h j i k)⟩ rfl rfl
  · intro i hi
    rw [clipped,ite_eq_right]
    rintro ⟨x,rfl⟩
    exact hi ⟨fun _ _ => x,rfl⟩

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]

private lemma label_charge {s : Finset E} (hs : s.Nonempty)
    (A : Type) [Fintype A] [Nonempty A] :
    (oneLabel s hs A).charge W = W s * Real.logb 2 (Fintype.card A) := by
  have := hs.to_subtype
  change (Bundle.single ((↑) : s → E) A).charge W = _
  rw [Bundle.single_charge,bits,Nat.card_eq_fintype_card]
  congr 2
  ext
  simp

variable [BorelSpace E] [Patch]

private lemma all [Nonempty (Spatial K E)] (sharp : Sharp K E) : Agreement K E where
  accurate := accurate sharp
  equality s hs A _ _ r hr := by
    have := hr.to_subtype
    have price (p : Spatial K E) :
        p.1 (tensorObj (oneLabel s hs A).layout (clip hs r)) = W s * Real.logb 2 r.card := by
      rw [clip_price,ideal,label_charge,Fintype.card_coe]
    obtain ⟨p,hp⟩ := attains (K := K) (tensorObj (oneLabel s hs A).layout (clip hs r))
    obtain ⟨pos,sq⟩ := clip_cos (K := K) hs r hr
    refine ⟨pos,sq,price,?_⟩
    change _ = P (tensorObj (oneLabel s hs A).layout (clip hs r)) +
      W s * Real.logb 2 ((cosine (clip hs r) ((oneLabel s hs A).Y K) ^ 2)⁻¹)
    rw [← hp,price,label_charge,sq,inv_div,Real.logb_div (by positivity) (by positivity)]
    ring
  simultaneous := by
    let cone : PointedCone ℝ C(Spatial K E,ℝ) := {
      carrier := {f | TestPass f}
      zero_mem' := TestPass.good (fun _ => le_rfl)
      add_mem' := TestPass.add
      smul_mem' := fun r _ h => TestPass.smul h r.val r.prop }
    obtain ⟨μ,prob,h⟩ := represent cone (fun _ => TestPass.good)
      (fun _ hp => TestPass.sound hp sharp)
    have i (x : Obj K E) : Integrable (fun p => p.1 x) μ :=
      (spatial_cont x).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine ⟨μ,prob,i,?_,?_⟩
    · intro s b hs x hx
      have pass := TestPass.price hs hx
      have mean := h _ pass
      simp only [ContinuousMap.coe_mk] at mean
      have ia (u : Obj K E) (r : ℝ) : Integrable (fun p => p.1 u + r) μ :=
        (i u).add (integrable_const _)
      rw [integral_sub (ia _ _) (integrable_const _),
        integral_add (i _) (integrable_const _)] at mean
      simpa using sub_nonneg.mp mean
    · intro x y hx hy
      rw [←integral_add (i x) (i y)]
      exact integral_congr_ae (.of_forall fun p => p.1.mul hx hy)

end OAI.NumberTheory.Transcendence.TensorRate.Copy

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

public theorem Correlation.of_prerequisites [Patch] [Barrier] : Correlation where
  agreement K E := by
    intro _ _ _ _ _ _ _ flat
    have : Nonempty (Spatial K E) := spatial_exists flat
    exact all (Barrier.sharp _ _ flat)

end OAI.NumberTheory.Transcendence.TensorRate.Copy
