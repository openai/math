module

public import OAI.NumberTheory.Langlands.CompactURep
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ProductLift
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ProductTile
import OAI.NumberTheory.Langlands.DualBridge
import OAI.NumberTheory.Langlands.HilbRep.TensorFin
import OAI.NumberTheory.Langlands.URep.URep
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.Schatten.Block
import OAI.NumberTheory.Langlands.SchattenFinite

/-!
# Tensor decomposition and fusion

Paper 3 §28
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

/-! ## Decomposing a finite-dimensional representation -/

section

open scoped InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A choice of unitary decomposition into irreducibles. -/
structure Slots (R : K →* E ≃ₗᵢ[ℂ] E) where
  I : Type
  [fin : Fintype I]
  tau : I → UDual K
  j : ∀ i, (tau i).Space →ₗᵢ[ℂ] E
  act (i k x) : j i ((tau i).isom k x) = R k (j i x)
  orth : OrthogonalFamily ℂ _ j
  total (V : Submodule ℂ E) : (∀ i x, j i x ∈ V) → V = ⊤

attribute [instance] Slots.fin

namespace Slots

lemma isHilbertSum [CompleteSpace E] {R : K →* E ≃ₗᵢ[ℂ] E} (s : Slots R) :
    IsHilbertSum ℂ _ s.j := by
  refine IsHilbertSum.mk s.orth ?_
  rw [s.total (⨆ i, (s.j i).range)]
  · exact Submodule.le_topologicalClosure _
  · intro i x
    exact (le_iSup (fun k => (s.j k).range) i) ⟨x,rfl⟩

variable (R : K →* E ≃ₗᵢ[ℂ] E) {V : Submodule ℂ E}

private def Stable (V : Submodule ℂ E) := ∀ k x, x ∈ V → R k x ∈ V

private def sub (h : Stable R V) : K →* V ≃ₗᵢ[ℂ] V where
  toFun k :=
    { toFun := fun x => ⟨R k x, h _ _ x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (R k) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (R k) c x.val)
      invFun := fun x => ⟨R k⁻¹ x, h _ _ x.property⟩
      left_inv := fun x => Subtype.ext (show R k⁻¹ (R k x) = x by simp)
      right_inv := fun x => Subtype.ext (show R k (R k⁻¹ x) = x by simp)
      norm_map' := fun x => (R k).norm_map x.val }
  map_one' := DFunLike.ext _ _ fun x : V => Subtype.ext (show R 1 x = x by simp)
  map_mul' a b := DFunLike.ext _ _ fun x : V =>
    Subtype.ext (show R (a*b) x = R a (R b x) by rw [map_mul]; rfl)

omit [TopologicalSpace K] in
private lemma stable_orth (h : Stable R V) : Stable R Vᗮ := by
  intro k x hx y hy
  have i := hx _ (h k⁻¹ _ hy)
  rw [← (R k).inner_map_map] at i
  simpa using i

private lemma total_sub (h : Stable R V) (s : Slots (sub R h))
    (W : Submodule ℂ E) (hw : ∀ i x, (s.j i x : E) ∈ W) : V ≤ W := by
  intro x hx
  change (⟨x,hx⟩ : V) ∈ W.comap V.subtype
  rw [s.total (W.comap V.subtype) hw]
  trivial

private def link [FiniteDimensional ℂ E]
    (h : Stable R V) (s : Slots (sub R h)) (t : Slots (sub R (stable_orth R h))) :
    Slots R where
  I := s.I ⊕ t.I
  tau := Sum.elim s.tau t.tau
  j
    | .inl i => V.subtypeₗᵢ.comp (s.j i)
    | .inr i => Vᗮ.subtypeₗᵢ.comp (t.j i)
  act
    | .inl i,k,x => congrArg Subtype.val (s.act i k x)
    | .inr i,k,x => congrArg Subtype.val (t.act i k x)
  orth := by
    rintro (i|i) (j|j) hij x y
    · exact s.orth (fun e => hij (congrArg _ e)) x y
    · exact (t.j j y).property _ (s.j i x).property
    · exact inner_eq_zero_symm.mpr ((t.j i x).property _ (s.j j y).property)
    · exact t.orth (fun e => hij (congrArg _ e)) x y
  total W hw := by
    apply top_unique
    rw [← show V ⊔ Vᗮ = ⊤ from Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact sup_le (total_sub R h s W (fun i => hw (.inl i)))
      (total_sub R _ t W (fun i => hw (.inr i)))

private def nil [Subsingleton E] : Slots R where
  I := Empty
  tau := Empty.elim
  j i := Empty.elim i
  act i := Empty.elim i
  orth := by rintro ⟨⟩
  total V _ := top_unique fun x _ => Subsingleton.elim (0:E) x ▸ V.zero_mem

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
variable [FiniteDimensional ℂ E]

lemma exists_slots (hc : ∀ x, Continuous (fun k => R k x)) : Nonempty (Slots R) := by
  induction hd : Module.finrank ℂ E using Nat.strong_induction_on generalizing E with
  | h n ih =>
    rcases subsingleton_or_nontrivial E with a | a
    · exact ⟨nil R⟩
    by_cases q : ∃ V, Stable R V ∧ V ≠ ⊥ ∧ V ≠ ⊤
    · have smaller (V : Submodule ℂ E) (h : Stable R V) (hne : V ≠ ⊤) :
          Nonempty (Slots (sub R h)) :=
        ih _ (hd ▸ Submodule.finrank_lt hne) (sub R h)
          (fun x => (hc x).subtype_mk _) rfl
      obtain ⟨V,h,hb,ht⟩ := q
      obtain ⟨s⟩ := smaller V h ht
      obtain ⟨t⟩ := smaller Vᗮ (stable_orth R h) (mt (V.orthogonal_eq_top_iff).mp hb)
      exact ⟨link R h s t⟩
    · have irr : UDual.Irred R := by
        refine ⟨a, fun V _ h => ?_⟩
        by_contra! e
        exact q ⟨V,h,e⟩
      have : CompleteSpace E := FiniteDimensional.complete ℂ E
      obtain ⟨τ,e,he⟩ := (UDual.exists_unique_of_irred R hc irr).exists
      exact ⟨{
        I := Unit
        tau := fun _ => τ
        j := fun _ => e.symm.toLinearIsometry
        act := fun _ k x => by
          change e.symm _ = R k (e.symm x)
          apply e.injective
          rw [he, e.apply_symm_apply, e.apply_symm_apply]
        orth := by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim
        total := fun W hw => top_unique (by
          intro y _
          obtain ⟨x,rfl⟩ := e.symm.surjective y
          exact hw () x)
      }⟩

end Slots

end

/-! ## Fusion from the tensor representation -/

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open ContinuousLinearMap
open _root_.TensorProduct (mapL)

private lemma bundle {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E → F → G)
    (la : ∀ x y z, f (x+y) z = f x z + f y z)
    (ls : ∀ (c : ℂ) x y, f (c • x) y = c • f x y)
    (ra : ∀ x y z, f x (y+z) = f x y + f x z)
    (rs : ∀ (c : ℂ) x y, f x (c • y) = c • f x y) :
    ∃ b : E →L[ℂ] F →L[ℂ] G, ∀ x y, b x y = f x y :=
  ⟨LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℂ f la ls ra rs)),
    fun _ _ => rfl⟩

variable {K : Type} [Group K] [TopologicalSpace K]
variable {ρ σ τ : UDual K}

private def cut (j : τ.Space →ₗᵢ[ℂ] Duo ρ σ) (x : Op ρ) (y : Op σ) : Op τ :=
  j.toContinuousLinearMap.adjoint ∘L mapL x y ∘L j.toContinuousLinearMap

private lemma exists_bundle (j : τ.Space →ₗᵢ[ℂ] Duo ρ σ) :
    ∃ b : Op ρ →L[ℂ] Op σ →L[ℂ] Op τ, ∀ x y, b x y = cut j x y := by
  refine bundle (cut j) ?_ ?_ ?_ ?_ <;> intros <;> unfold cut
  · rw [TensorProduct.mapL_add_left, add_comp, comp_add]
  · rw [TensorProduct.mapL_smul_left, smul_comp, comp_smul]
  · rw [TensorProduct.mapL_add_right, add_comp, comp_add]
  · rw [TensorProduct.mapL_smul_right, smul_comp, comp_smul]

private lemma twin_trace (x : Op ρ) (y : Op σ) :
    trace (mapL x y) = trace x * trace y := by
  rw [trace_eq, trace_eq, trace_eq, TensorProduct.toLinearMap_mapL,
    LinearMap.trace_tensorProduct']

private lemma cut_act {j : τ.Space →ₗᵢ[ℂ] Duo ρ σ} (h : Branch j) x y k :
    cut j (x ∘L compactOp ρ k) (y ∘L compactOp σ k) = cut j x y ∘L compactOp τ k := by
  unfold cut
  rw [TensorProduct.mapL_comp]
  simp only [comp_assoc, h k]

private lemma duoAction (ρ σ : UDual K) :
    ∃ R : K →* Duo ρ σ ≃ₗᵢ[ℂ] Duo ρ σ,
      (∀ x, Continuous (fun k => R k x)) ∧
      ∀ k x, R k x = mapL (compactOp ρ k) (compactOp σ k) x := by
  have h := ρ.urep.unitary_toHilbRep.tensorFin σ.urep.unitary_toHilbRep
  exact ⟨h.iso, (ρ.urep.toHilbRep.tensorFin σ.urep.toHilbRep).continuous_ρ, fun _ _ => rfl⟩

variable {R : K →* Duo ρ σ ≃ₗᵢ[ℂ] Duo ρ σ} (S : Slots R)

private lemma cut_trace (x : Op ρ) (y : Op σ) :
    trace x * trace y = ∑ i, trace (cut (S.j i) x y) := by
  rw [← twin_trace]
  simpa only [tsum_fintype, cut] using
    ((isTraceClass_of_finite_dom (mapL x y)).hasSum_compression S.isHilbertSum).tsum_eq.symm

private lemma cut_fee (x : Op ρ) (y : Op σ) :
    ∑ i, eTraceNorm (cut (S.j i) x y) ≤ eTraceNorm (mapL x y) := by
  simpa only [tsum_fintype, cut] using tsum_eTraceNorm_compression_le S.orth S.orth (mapL x y)

variable [MeasurableSpace K] [BorelSpace K] [Wave K]

private lemma fuse_slots (h : ∀ i, Branch (S.j i))
    (hf : ∀ (x : Op ρ) (y : Op σ), eTraceNorm (mapL x y) ≤ eTraceNorm x * eTraceNorm y) :
    Nonempty (Fusion ρ σ) := by
  choose route hr using fun i => exists_bundle (S.j i)
  refine ⟨{
    I := S.I
    tau := S.tau
    route := route
    trace_id := fun x y k => ?_
    fee := fun x y => ?_
    weight_le := fun i => (h i).weight'_le
  }⟩
  · simp_rw [hr, ← fun i => cut_act (h i)]
    exact cut_trace S _ _
  · simp_rw [hr]
    exact (cut_fee S _ _).trans (hf ..)

theorem fuse [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (hf : ∀ (x : Op ρ) (y : Op σ), eTraceNorm (mapL x y) ≤ eTraceNorm x * eTraceNorm y) :
    Nonempty (Fusion ρ σ) := by
  obtain ⟨R,c,h⟩ := duoAction ρ σ
  obtain ⟨S⟩ := Slots.exists_slots R c
  exact fuse_slots S (fun i k => DFunLike.ext _ _ fun x =>
    (S.act i k x).trans (h k _)) hf

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
