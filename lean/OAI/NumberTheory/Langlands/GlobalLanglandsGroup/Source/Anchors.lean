module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Arena
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.PSeries

/-!
# Riesz vectors on levels

Suppose a functional on some space of test vectors is controlled on
each "level" submodule by a sum of Hilbert norms times a polynomial
in the level. Represent it as a sum of pairings. After rescaling,
these anchors meet the square summability condition of the transfer
principle. In particular they can be transferred between plays retaining a
uniform polynomial bound.
-/

open InnerProductSpace
open scoped InnerProductSpace NNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

section

variable {I E H : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

public lemma pairings_of_bounded {C : ℝ} (hC : 0 ≤ C) {f : E →ₗ[ℂ] ℂ} {D : I → E →ₗ[ℂ] H}
    (h : ∀ x, ‖f x‖ ≤ C * ∑ i, ‖D i x‖) :
    ∃ u : I → H, (∀ i, ‖u i‖ ≤ C) ∧ ∀ x, f x = ∑ i, ⟪u i, D i x⟫_ℂ := by
  classical
  let d := LinearMap.pi D
  let k : ℝ≥0 := ⟨C, hC⟩
  let p : Seminorm ℂ (E × (I → H)) := k •
    ∑ i, (normSeminorm ℂ H).comp ((LinearMap.proj i).comp (LinearMap.snd ℂ E (I → H)))
  have hp (x) : p x = C * ∑ i, ‖x.2 i‖ := by simp [p]; rfl
  let e := (f.comp (LinearMap.fst ..)).comp d.graph.subtype
  have he (z : d.graph) : ‖e z‖ ≤ p z := by
    have hz : d z.val.1 = z.val.2 := Eq.symm z.prop
    rw [hp, ← hz]
    exact h _
  obtain ⟨g, hg, hb⟩ := Module.Dual.exists_extension_of_le_seminorm _ e he
  simp only [hp] at hb
  let a := g.comp (LinearMap.inr ..)
  have ha (x) : f x = a (d x) := by
    have hz : g (x, 0) = 0 := by simpa using hb (x, 0)
    calc
      _ = g (x, d x) := (hg ⟨_, show (x, d x) ∈ d.graph from rfl⟩).symm
      _ = g (0, d x) := by
        rw [show (x, d x) = (x, 0) + (0, d x) by simp, map_add, hz, zero_add]
  have hbd (i : I) (v : H) : ‖a (Pi.single i v)‖ ≤ C * ‖v‖ := by
    simpa [a, Pi.single_apply, apply_ite (‖·‖)] using hb (0, Pi.single i v)
  let l (i : I) := (a.comp (LinearMap.single _ _ i)).mkContinuous C (hbd i)
  refine ⟨fun i => (toDual ℂ H).symm (l i), fun i => ?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact (l i).opNorm_le_bound hC (hbd i)
  · rw [ha, ← Finset.univ_sum_single (d x), map_sum]
    exact Finset.sum_congr rfl fun i _ => (toDual_symm_apply (y := l i)).symm

omit [CompleteSpace H] in
public lemma pairings_bound {C : ℝ} {u : I → H}
    (hu : ∀ i, ‖u i‖ ≤ C) (v : I → H) :
    ‖∑ i, ⟪u i, v i⟫_ℂ‖ ≤ C * ∑ i, ‖v i‖ := by
  rw [Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))

omit [CompleteSpace H] in
private lemma summable_scaled {C : ℝ} {d : ℕ} {u : ℕ → I → H}
    (hu : ∀ m i, ‖u m i‖ ≤ C * (m+1 : ℝ) ^ d) :
    Summable (fun p : I × ℕ =>
      ‖((((p.2+1 : ℝ) ^ (d+1))⁻¹ : ℝ) : ℂ) • u p.2 p.1‖ ^ 2) := by
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => ?_, (hasSum_fintype _).summable⟩
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hs
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (((m+1 : ℝ) ^ (d+1))⁻¹ * (C * (m+1 : ℝ) ^ d)) ^ 2 := by gcongr; apply hu
    _ = _ := by push_cast; rw [pow_succ _ d]; field_simp

end

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G]
  {I E : Type} [Fintype I] [AddCommGroup E] [Module ℂ E]
  {P : Source G}

public lemma anchors (hp : P.HasTransfer) (L : ℕ → Submodule ℂ E)
    {f : E →ₗ[ℂ] ℂ} {D : I → E →ₗ[ℂ] P.π} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (h : ∀ m x, x ∈ L m → ‖f x‖ ≤ C * (m+1 : ℝ) ^ d * ∑ i, ‖D i x‖) :
    ∃ (A : Arena P (I × ℕ)) (z : ℕ → I → A.V),
      A.Transfer ∧
      (∀ m x, x ∈ L m → f x = ∑ i, ⟪A.embed (z m i), D i x⟫_ℂ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ {Q} (R : A.Play Q) m i,
        ‖R.vec (z m i)‖ ≤ B * (m+1 : ℝ) ^ (d+1) := by
  choose u hu he using fun (m : ℕ) =>
    pairings_of_bounded (f := f.comp (L m).subtype)
      (D := fun i => (D i).comp (L m).subtype)
      (C := C * (m+1 : ℝ) ^ d) (by positivity) (fun x => h m _ x.prop)
  obtain ⟨A, ha, ht⟩ := hp _ (summable_scaled hu)
  let z (m : ℕ) (i : I) := (((m+1 : ℝ) ^ (d+1) : ℝ) : ℂ) • A.mark (i, m)
  have hz m i : A.embed (z m i) = u m i := by
    unfold z
    rw [map_smul, ha, Complex.ofReal_inv, smul_inv_smul₀]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨A, z, ht, fun m x hx => ?_, max A.cap 0, le_max_right _ _, ?_⟩
  · simp only [hz]
    exact he m ⟨x, hx⟩
  · intro Q R m i
    unfold z
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right ((R.bound _).trans (le_max_left _ _)) (by positivity)

/-- Common representer for pairing after applying elements of the algebra. -/
public lemma Arena.represent {ι : Type} (A : Arena P ι)
    (z : I → A.V) (b : I → P.A) :
    ∃ y : A.V, ∀ {Q} (R : A.Play Q) (x : Q.π),
      ⟪R.vec y, x⟫_ℂ = ∑ i, ⟪R.vec (z i), R.rep (b i) x⟫_ℂ := by
  refine ⟨∑ i, A.act (star (b i)) (z i), ?_⟩
  intro Q R x
  simp only [map_sum, sum_inner, R.vec_act, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

public lemma Arena.ext_original {ι : Type} (A : Arena P ι) {y y' : A.V}
    (h : ∀ x, ⟪A.original.vec y, x⟫_ℂ = ⟪A.original.vec y', x⟫_ℂ) :
    y = y' :=
  A.injective (ext_inner_right ℂ h)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source
