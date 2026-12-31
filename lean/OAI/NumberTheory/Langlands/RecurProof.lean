module

public import OAI.NumberTheory.Langlands.Recur
public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.IndSpec.CompactIso
import OAI.NumberTheory.Langlands.Blocks.PrincipalStages
import OAI.NumberTheory.Langlands.TowerProof
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.LieTheory.Langlands.Units
import OAI.Analysis.Langlands.ClosedGraph

/-!
# Principal recursion

Apply stages, noting that one factor of the inner induction
is a character induced from the whole group. We identify the
inner induction as `principalStep` via restriction of continuous
sections to the other factor.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
namespace Arch

open Analysis.Langlands LieTheory LieTheory.Langlands MeasureTheory.Langlands

open Blocks HilbRep IndSpec
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {n : ℕ}

local notation "s" => lastBlocks n
abbrev Levi (n : ℕ) (K : Type) [NontriviallyNormedField K] :=
  ∀ i, MGL ((lastBlocks n).size i) K

local notation "M" => Levi n K

def pair {A : Bool → Type} (x : A false) (y : A true) : ∀ b, A b
  | false => x
  | true => y

def fstIncl : MGL n K →ₜ* M where
  toFun x := pair x 1
  map_one' := funext (fun | false => rfl | true => rfl)
  map_mul' _ _ := funext (fun | false => rfl | true => (mul_one _).symm)
  continuous_toFun := continuous_pi (fun | false => continuous_id | true => continuous_const)

lemma smooth_extend [IsArch K] (τ : HilbRep (MGL n K)) (χ : LocalChar K) :
    ∃ e : (extendLast τ χ).Smooth ≃L[ℂ] τ.Smooth, ∀ v, (e v).val = v.val := by
  let σ := extendLast τ χ
  let p : M →ₜ* MGL n K := ⟨Pi.evalMonoidHom _ false, continuous_apply _⟩
  have hs (v : τ.Smooth) : Langlands.Smooth (fun g => σ.ρ g v.val) :=
    (isC_val.comp_hom (lastChar χ)).smul (v.property.comp_hom p)
  obtain ⟨L, hL⟩ := closedGraph_factor σ.sVal (fun _ _ => HilbRep.Smooth.ext)
    τ.sVal (fun v => ⟨⟨v.val, hs v⟩, rfl⟩)
  have ht (v : σ.Smooth) : Langlands.Smooth (fun g => τ.ρ g v.val) := by
    have eqn (g : MGL n K) : τ.ρ g v.val = σ.ρ (fstIncl g) v.val := by
      change _ = (χ (MGL.det (1 : MGL 1 K)) : ℂ) • τ.ρ g v.val
      simp
    simp_rw [eqn]
    exact v.property.comp_hom fstIncl
  obtain ⟨T, hT⟩ := closedGraph_factor τ.sVal (fun _ _ => HilbRep.Smooth.ext)
    σ.sVal (fun v => ⟨⟨v.val, ht v⟩, rfl⟩)
  exact ⟨ContinuousLinearEquiv.equivOfInverse' T L
    (ContinuousLinearMap.ext fun v => HilbRep.Smooth.ext ((hT _).trans (hL v)))
    (ContinuousLinearMap.ext fun v => HilbRep.Smooth.ext ((hL _).trans (hT v))), hT⟩

variable (χ : Fin (n+1) → LocalChar K)

local notation "T" => innerOnesSpec s K
local notation "B" => innerLine s χ
local notation "U" => lowerSpec (ones n) K
local notation "A" => leviLine (ones n) (χ ∘ Fin.castSucc)
local notation "ψ" => lastChar (n := n) (χ (Fin.last n))

lemma line_fst (q : ∀ i, ((s).innerOnes i).lower K) (v : ℂ) :
    (B).ρ ((T).proj q) v =
      (ψ ((T).emb q) : ℂ) • (A).ρ ((U).proj (q false)) v := by
  have h₀ : χ ∘ (s).coord false = χ ∘ Fin.castSucc := by
    funext i
    rw [Function.comp_apply, Function.comp_apply]
    have h : (s).coord false i = i.castSucc := by
      apply Fin.ext
      exact val_coord_bin_false _ i
    rw [h]
  have h₁ (j) : (s).coord true j = Fin.last n := by
    apply Fin.ext
    rw [val_coord_bin_true]
    have : j.val = 0 := Fin.fin_one_eq_zero j ▸ rfl
    rw [this]; rfl
  have h : ((s).innerOnes true).leviChar (χ ∘ (s).coord true) ((T).proj q true) =
      ψ ((T).emb q) := by
    change _ = χ (Fin.last n) (MGL.det (q true).val)
    rw [leviChar_apply, det_lower, map_prod]
    simp only [Function.comp_apply, h₁]
    rfl
  rw [innerLine_ρ, Fintype.prod_bool, h₀, h, mul_assoc, leviLine_ρ]
  rfl

lemma half_fst (q : ∀ i, ((s).innerOnes i).lower K) :
    (T).half q = (U).half (q false) := by
  rw [pi_half, Fintype.prod_bool, half_all _ (q true), one_mul]

omit [LocalFld K] in
lemma ψ_fst (g) : ψ (fstIncl g) = 1 := by
  change χ _ (MGL.det (1 : MGL 1 K)) = _
  simp

def restrict (f : (T).sections B) : (U).sections A :=
  ⟨_, f.property.1.comp fstIncl.continuous, fun p g => by
    let q : ∀ i, ((s).innerOnes i).lower K := pair p 1
    have eqn : (T).emb q = fstIncl ((U).emb p) := by funext i; cases i <;> rfl
    change f.val (fstIncl _) = _
    rw [map_mul, ← eqn, f.property.2, line_fst, half_fst, eqn,
      ψ_fst, Units.val_one, one_smul]
    rfl⟩

lemma restrict_formula (f : (T).sections B) (g) :
    f.val g = (ψ g : ℂ) • (restrict χ f).val (g false) := by
  let q : ∀ i, ((s).innerOnes i).lower K :=
    pair 1 ⟨g true, lower_all _ _⟩
  have eqn : (T).emb q * fstIncl (g false) = g :=
    funext (fun | false => one_mul _ | true => mul_one _)
  have h := f.property.2 q (fstIncl (g false))
  rw [eqn, line_fst, half_fst, show q false = 1 from rfl, map_one, map_one, map_one,
    Complex.ofReal_one, one_smul] at h
  exact h

lemma restrict_surjective : Function.Surjective (restrict χ) := by
  intro f
  let F (g : M) : A := (ψ g : ℂ) • f.val (g false)
  refine ⟨⟨F, (Units.continuous_val.comp (ψ).continuous).smul
    (f.property.1.comp (continuous_apply false)), fun q g => ?_⟩, ?_⟩
  · rw [line_fst, half_fst]
    dsimp only [F]
    have h : ((T).emb q * g) false = (U).emb (q false) * g false := rfl
    rw [map_mul, Units.val_mul, h, f.property.2, map_smul, smul_comm, mul_smul]
  · refine Subtype.ext (funext fun g => ?_)
    change F (fstIncl g) = _
    unfold F; rw [ψ_fst, Units.val_one, one_smul]; rfl

lemma restrict_shift (f : (T).sections B) (g : M) :
    restrict χ ((T).shift B g f) =
      (ψ g : ℂ) • (U).shift A (g false) (restrict χ f) := by
  refine Subtype.ext (funext fun x => ?_)
  change f.val (fstIncl x * g) = _
  rw [restrict_formula, map_mul, ψ_fst, one_mul]; rfl

open _root_.MeasureTheory

lemma mean_fst [(T).CompactSound] [(U).CompactSound] (F : M → ℂ)
    (f : MGL n K → ℂ) (hc : Continuous f)
    (h : ∀ k : (T).K, F k = f (k.val false)) :
    (T).kMean F = (U).kMean f := by
  have := (T).compact
  have := (U).compact
  borelize ((T).K : Type) ((U).K : Type)
  let p : (T).K →ₜ* (U).K :=
    { toFun k := ⟨k.val false, k.property false⟩
      continuous_toFun := ((continuous_apply false).comp continuous_subtype_val).subtype_mk _
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hp : Function.Surjective p :=
    fun k => ⟨⟨fstIncl k, fun
      | false => k.property
      | true => Subgroup.one_mem _⟩, rfl⟩
  rw [kMean_eq, kMean_eq, ← (haarProb_preserving p hp).map_eq]
  refine Eq.trans ?_ (integral_map p.continuous.measurable.aemeasurable
    (hc.comp continuous_subtype_val).aestronglyMeasurable).symm
  exact integral_congr_ae (Filter.Eventually.of_forall h)

lemma restrict_inner [(T).CompactSound] [(U).CompactSound] (f g : (T).sections B) :
    ⟪(T).encode B f, (T).encode B g⟫_ℂ =
      ⟪(U).encode A (restrict χ f), (U).encode A (restrict χ g)⟫_ℂ := by
  rw [((T).compactModel _).inner_eq, ((U).compactModel _).inner_eq]
  refine mean_fst _ _ ((restrict χ f).property.1.inner (restrict χ g).property.1)
    (fun k => ?_)
  have := (T).compact
  rw [restrict_formula χ f, restrict_formula χ g]
  change inner ℂ ((ψ k : ℂ) • ((restrict χ f).val _ : ℂ))
    ((ψ k : ℂ) • ((restrict χ g).val _ : ℂ)) = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    norm_char_eq_one _ _ k]
  norm_num

lemma inner_iso [(T).CompactSound] [(U).CompactSound] :
    ∃ L : (T).ind B ≃ₗᵢ[ℂ] principalStep χ,
      ((T).ind B).Intertwines (principalStep χ) L ∧
      ∀ f, L ((T).encode B f) = (U).encode A (restrict χ f) := by
  let X : (U).sections A → (U).ind A := (U).encode A
  refine exists_iso_of_gram (σ := principalStep χ) ((T).encode B) (X ∘ restrict χ)
    (((T).compactModel _).dense.mono Submodule.subset_span)
    ?_ (restrict_inner χ) ?_
  · rw [(restrict_surjective χ).range_comp]
    exact ((U).compactModel _).dense.mono Submodule.subset_span
  · intro g f
    refine ⟨_, (T).encode_shift _ g f, ?_⟩
    rw [Function.comp_apply, restrict_shift, show X = (U).encode A from rfl, map_smul, encode_shift]
    rfl

lemma recursion [IsArch K] [HasLowerRegular] [CanInduct] : RecIso χ := by
  have := HasArchInd.of_regular
  have : (T).Sound := (s).sound_innerOnes
  obtain ⟨L, hL, hres⟩ := inner_iso χ
  obtain ⟨E, he, h⟩ := ((s).stages_principal χ).exists_iso L hL
  refine ⟨E, he, fun v v' hv => ?_⟩
  obtain ⟨f, hf, he⟩ := h v v' hv 1
  rw [sect_one, hres] at hf
  obtain ⟨D, hD⟩ := smooth_extend (principalTail χ) (χ (Fin.last n))
  let w := D (((s).lowerSpec K).eval (principalStep χ) v')
  refine ⟨w, hD _, ?_⟩
  have ew : (U).encode A (restrict χ f) = w.val := hf.trans (hD _).symm
  change (U).sect A w 1 = _
  rw [(U).sect_of_encode_of_isEval _ ((U).isEval _) _ _ ew]
  have h1 := he 1
  rw [map_one, mul_one, map_one, map_one, Complex.ofReal_one, one_smul] at h1
  change f.val (fstIncl 1) = _
  rw [map_one]
  exact h1.symm

end Arch

public theorem HasArchRecur.of_regular [HasLowerRegular] [CanInduct] : HasArchRecur :=
  letI := HasArchInd.of_regular
  { recIso := fun χ => Arch.recursion χ
    extendLast_smooth := fun τ χ => Arch.smooth_extend τ χ }

end OAI.NumberTheory.Langlands
