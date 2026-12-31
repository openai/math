module

public import OAI.NumberTheory.Langlands.PeterWeyl
public import OAI.NumberTheory.Langlands.UDual.Schur
public import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.Unitary
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Peter–Weyl: expansion by irreducibles
-/

open MeasureTheory

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

open scoped InnerProductSpace ComplexConjugate TensorProduct

lemma URep.coeff_mem_trig (X : URep G) (i j : Fin X.dim) :
    X.coeff i j ∈ trig G :=
  Submodule.subset_span ⟨X, i, j, rfl⟩

private lemma coeff_mem_of_iso {P : Submodule ℂ C(G, ℂ)} {X : FRep ℂ G} {Y : URep G}
    (h : X.Iso Y.rep) (hc : ∀ i j, Y.coeff i j ∈ P)
    (x : X) (p : X →ₗ[ℂ] ℂ) (f : C(G, ℂ)) (hf : ∀ g, f g = p (X.ρ g x)) : f ∈ P := by
  obtain ⟨e⟩ := h
  let i : X ≃ₗ[ℂ] Y.Space := e.toLinearEquiv
  obtain ⟨y, hy⟩ := (InnerProductSpace.toDual ℂ Y.Space).surjective
    (p ∘ₗ i.symm.toLinearMap).toContinuousLinearMap
  refine Y.coeff_mem_of_all y (i x) f (fun g ↦ ?_) hc
  have : i (X.ρ g x) = Y.act g (i x) := e.isIntertwining _ _ g x
  rw [hf, ← this, ← InnerProductSpace.toDual_apply_apply, hy]
  exact congrArg p (i.symm_apply_apply _).symm

lemma FRep.UNITARY.coeff_mem_trig {X : FRep ℂ G} (h : X.UNITARY)
    (x : X) (p : X →ₗ[ℂ] ℂ) (f : C(G, ℂ)) (hf : ∀ g, f g = p (X.ρ g x)) : f ∈ trig G :=
  coeff_mem_of_iso h.choose_spec (URep.coeff_mem_trig _) x p f hf

private lemma sub_unitary (X : URep G) (S : X.rep.Subrep) :
    (X.rep.sub S).UNITARY := by
  refine (FRep.UNITARY_iff _).mpr ⟨?_, ?_⟩
  · intro x f
    obtain ⟨g, rfl⟩ := LinearMap.exists_extend (p := S.toSubmodule) f
    exact X.isContinuous_rep _ g
  · intro x f
    obtain ⟨g, rfl⟩ := LinearMap.exists_extend (p := S.toSubmodule) f
    exact X.rep_UNITARY.bounded _ g

private lemma atoms (X : URep G) : sSup {S : X.rep.Subrep | IsAtom S} = ⊤ := by
  have := X.rep.semisimple_iff_module.mp X.rep_UNITARY.semisimple
  apply top_unique
  rw [← X.rep.asSubmodule.le_iff_le, map_top, ← sSup_atoms_eq_top]
  refine sSup_le fun T hT ↦ ?_
  obtain ⟨S, rfl⟩ := X.rep.asSubmodule.surjective T
  exact X.rep.asSubmodule.monotone (le_sSup ((X.rep.asSubmodule.isAtom_iff _).mp hT))

variable (G) in
theorem trig_eq_span :
    trig G = Submodule.span ℂ {f | ∃ (X : UDual G) (i j : Fin X.dim), f = X.coeff i j} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨X, i, j, rfl⟩
    let p : X.rep →ₗ[ℂ] ℂ := EuclideanSpace.projₗ i
    let l : X.rep →ₗ[ℂ] C(G, ℂ) :=
      { toFun x := ⟨_, X.isContinuous_rep x p⟩
        map_add' x y := ContinuousMap.ext fun g ↦ by simp
        map_smul' r x := ContinuousMap.ext fun g ↦ by simp }
    let Q := Submodule.span ℂ {f | ∃ (X : UDual G) (i j : Fin X.dim), f = X.coeff i j}
    have ht : ⊤ ≤ Q.comap l := by
      rw [← Subrepresentation.toSubmodule_top (ρ := X.rep.ρ), ← atoms X,
        Subrepresentation.toSubmodule_sSup]
      refine iSup₂_le fun S hS x hx ↦ ?_
      obtain ⟨Y, hY⟩ := sub_unitary X S
      have iso := hY.trans Y.cl_iso.symm
      let Z : UDual G := ⟨Y.cl, iso.simple.mp ((FRep.simple_sub_iff _ _).mpr hS)⟩
      exact coeff_mem_of_iso (P := Q) (Y := Z.urep) iso
        (fun i j ↦ Submodule.subset_span ⟨Z, i, j, rfl⟩)
        ⟨x, hx⟩ (p ∘ₗ S.toSubmodule.subtype) (l x) (fun _ ↦ rfl)
    have eq : X.coeff i j = l (EuclideanSpace.single j 1) :=
      ContinuousMap.ext fun g ↦ (X.act_single g i j).symm
    rw [eq]
    exact ht Submodule.mem_top
  · rintro _ ⟨X, i, j, rfl⟩
    exact X.urep.coeff_mem_trig i j

lemma one_mem_trig : (1 : C(G, ℂ)) ∈ trig G :=
  FRep.unitary_one.coeff_mem_trig (1 : ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ) _ (fun _ ↦ rfl)

lemma star_mem_trig {f : C(G, ℂ)} (h : f ∈ trig G) : star f ∈ trig G := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx
  | mem f h =>
    obtain ⟨X, i, j, rfl⟩ := h
    refine X.rep_UNITARY.dual.coeff_mem_trig (EuclideanSpace.projₗ j)
      (Module.Dual.eval ℂ X.Space (EuclideanSpace.single i 1)) _ (fun g ↦ ?_)
    change star (X.ρ g i j) = X.act g⁻¹ (EuclideanSpace.single i 1) j
    rw [X.act_single, X.ρ_inv]
    rfl

lemma mul_mem_trig {f f' : C(G, ℂ)} (h : f ∈ trig G) (h' : f' ∈ trig G) :
    f * f' ∈ trig G := by
  induction h, h' using Submodule.span_induction₂ with
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | add_right _ _ _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul_left _ _ _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | smul_right _ _ _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mem_mem f f' hf hf' =>
    obtain ⟨X, i, j, rfl⟩ := hf
    obtain ⟨Y, k, l, rfl⟩ := hf'
    let p := (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map (EuclideanSpace.projₗ i) (EuclideanSpace.projₗ k)
    let x : X.Space := EuclideanSpace.single j 1
    let y : Y.Space := EuclideanSpace.single l 1
    refine (X.rep_UNITARY.tensor Y.rep_UNITARY).coeff_mem_trig (x ⊗ₜ[ℂ] y) p _ fun g ↦ ?_
    change _ = p (TensorProduct.map (X.act g) (Y.act g) (x ⊗ₜ[ℂ] y))
    rw [TensorProduct.map_tmul]
    unfold p
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    exact congrArg₂ (· * ·) (X.act_single g i j).symm (Y.act_single g k l).symm

open Topology

instance [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] : Countable (UDual G) := by
  classical
  borelize G
  let χ (X : UDual G) : C(G, ℂ) := ⟨_, X.urep.continuous_char⟩
  let := TopologicalSpace.induced χ inferInstance
  have he : IsInducing χ := ⟨rfl⟩
  have := he.secondCountableTopology
  have : DiscreteTopology (UDual G) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun X ↦ ?_
    let F (Y : UDual G) := ∫ g, X.char g * conj (Y.char g) ∂haarProb G
    have hc : Continuous F := by
      let L : C(G, ℂ) →ₗ[ℂ] ℂ :=
        { toFun f := ∫ g, f g ∂haarProb G
          map_add' f f' := integral_add
            (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (f'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          map_smul' a f := integral_const_mul a f }
      have hb (f) : ‖L f‖ ≤ 1 * ‖f‖ := by
        change ‖∫ g, f g ∂haarProb G‖ ≤ _
        simpa using norm_integral_le_of_norm_le_const (μ := haarProb G)
          (Filter.Eventually.of_forall f.norm_coe_le_norm)
      exact (L.mkContinuous 1 hb).continuous.comp
        ((continuous_const (y := χ X)).mul he.continuous.star)
    have : {X} = F ⁻¹' {0}ᶜ := by ext Y; simp [F, UDual.char_orthonormal, eq_comm]
    rw [this]
    exact isClosed_singleton.isOpen_compl.preimage hc
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem exists_udual_separates {g h : G} (hne : g ≠ h) :
    ∃ X : UDual G, X.ρ g ≠ X.ρ h := by
  by_contra! he
  obtain ⟨X, hX⟩ := urep_separate (isClosed_singleton (x := h)) hne
  refine hX h rfl (Matrix.ext fun i j ↦ ?_)
  have aux (f : C(G, ℂ)) (hf : f ∈ trig G) : f g = f h := by
    rw [trig_eq_span] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨Y, k, l, rfl⟩ := hf
      exact congrArg (fun A ↦ A k l) (he Y)
    | zero => rfl
    | add _ _ _ _ hx hy => exact congrArg₂ (· + ·) hx hy
    | smul _ _ _ hx => rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, hx]
  exact aux _ (X.coeff_mem_trig i j)

private theorem approx_char_avg [MeasurableSpace G] [BorelSpace G]
    (f : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (UDual G)) (c : UDual G → ℂ),
      ∀ g, ‖(∫ h, f (h * g * h⁻¹) ∂haarProb G) - ∑ X ∈ s, c X * X.char g‖ < ε := by
  obtain ⟨F, hF, he⟩ := (dense_trig G).exists_dist_lt f hε
  have int (φ : C(G, ℂ)) g :
      Integrable (fun h ↦ φ (h * g * h⁻¹)) (haarProb G) :=
    (φ.continuous.comp ((continuous_id.mul continuous_const).mul
      continuous_inv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let l (g : G) : (UDual G →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun X ↦ X.char g
  have : ∃ c : UDual G →₀ ℂ,
      ∀ g, ∫ h, F (h * g * h⁻¹) ∂haarProb G = l g c := by
    clear he
    change F ∈ trig G at hF
    rw [trig_eq_span] at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨X, i, j, rfl⟩ := hF
      refine ⟨Finsupp.single X (if i = j then (X.dim : ℂ)⁻¹ else 0), fun g ↦ ?_⟩
      rw [show ∫ h, X.coeff i j (h * g * h⁻¹) ∂haarProb G = _ from X.integral_ρ_conj g i j]
      by_cases h : i = j <;> simp [l, h, div_eq_inv_mul]
    | zero => exact ⟨0, by simp⟩
    | add F F' _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, fun g ↦ by rw [map_add, ← hc, ← hd]; exact integral_add (int F g) (int F' g)⟩
    | smul a _ _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨a • c, fun g ↦ by rw [map_smul, ← hc]; exact integral_const_mul _ _⟩
  obtain ⟨c, hc⟩ := this
  refine ⟨c.support, c, fun g ↦ ?_⟩
  change ‖_ - l g c‖ < ε
  rw [← hc, ← integral_sub (int f g) (int F g)]
  rw [dist_eq_norm] at he
  refine lt_of_le_of_lt ?_ he
  simpa using norm_integral_le_of_norm_le_const
    (μ := haarProb G) (f := fun h ↦ f (h * g * h⁻¹) - F (h * g * h⁻¹))
    (Filter.Eventually.of_forall fun h ↦ (f - F).norm_coe_le_norm _)

theorem approx_char (f : C(G, ℂ)) (hf : ∀ g h, f (g * h * g⁻¹) = f h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (UDual G)) (c : UDual G → ℂ),
      ∀ g, ‖f g - ∑ X ∈ s, c X * X.char g‖ < ε := by
  borelize G
  simpa [hf] using approx_char_avg f hε
theorem isConj_of_char_eq (g h : G)
    (he : ∀ X : UDual G, X.char g = X.char h) : IsConj g h := by
  by_contra hn
  borelize G
  have closed (g : G) : IsClosed (Set.range fun x ↦ x * g * x⁻¹) :=
    (isCompact_range ((continuous_id.mul continuous_const).mul continuous_inv)).isClosed
  have dis : Disjoint (Set.range fun x ↦ x * g * x⁻¹) (Set.range fun x ↦ x * h * x⁻¹) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hn ((isConj_iff.mpr hx).trans (isConj_iff.mpr hy).symm)
  obtain ⟨f, hg, hh, -⟩ := exists_continuous_zero_one_of_isClosed (closed g) (closed h) dis
  let F : C(G, ℂ) := ⟨_, Complex.continuous_ofReal.comp f.continuous⟩
  have hg' x : F (x * g * x⁻¹) = 0 := by
    change (f _ : ℂ) = _
    exact_mod_cast hg (Set.mem_range_self x)
  have hh' x : F (x * h * x⁻¹) = 1 := by
    change (f _ : ℂ) = _
    exact_mod_cast hh (Set.mem_range_self x)
  obtain ⟨s, c, hc⟩ := approx_char_avg F (ε := 1/2) (by norm_num)
  have lo := hc g
  simp [hg', he] at lo
  have hi := hc h
  simp [hh'] at hi
  linarith [norm_sub_norm_le (1 : ℂ) (∑ X ∈ s, c X * X.char h), norm_one (α := ℂ)]

end OAI.NumberTheory.Langlands
