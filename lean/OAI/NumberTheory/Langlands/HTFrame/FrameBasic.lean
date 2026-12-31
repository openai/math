module

public import OAI.NumberTheory.Langlands.HTFrameAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.ArithmeticGeometry.Langlands.CycloRes

/-!
# Basic consequences of the frame criterion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame

open ArithmeticGeometry.Langlands


open FRep Module

variable [PeriodRings] [GeoFrameAPI]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal K)}

omit [PeriodRings] [GeoFrameAPI] in
/-- Eliminate a choice of lifts and coefficient embedding. -/
lemma withChoice (τ : PEmbedding p K) {P : Prop}
    (H : ∀ (c : ClosureHom ℚ_[p] K), Isometry c.base →
      ∀ (σ : Gp p), (∀ x, c.bar (σ (τ.1 x)) = algebraMap K _ x) → P) : P := by
  let c := pClosure K p τ.resChar_eq
  have hc := isometry_pClosure K p τ.resChar_eq
  obtain ⟨σ, he⟩ := c.exists_map_label hc τ
  exact H c hc σ he

lemma card (h : X.LocalGeometric) (τ : PEmbedding p K) :
    (X.localHT τ).card = X.dim := by
  refine withChoice τ fun c hc σ he => ?_
  obtain ⟨⟨w, M, hM⟩, hw⟩ := h.htFrame c hc τ σ he (finBasis _ X)
  rw [hw w M hM]
  simp [FRep.dim]

lemma galRes {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L) (hf : Isometry f.base) (τ : PEmbedding p L)
    (h : X.LocalGeometric) (h' : (X.galRes f).LocalGeometric) :
    (X.galRes f).localHT τ = X.localHT (τ.comp f.base hf) := by
  let υ := τ.comp f.base hf
  let c := pClosure K p υ.resChar_eq
  have hc : Isometry c.base := isometry_pClosure K p υ.resChar_eq
  have hfc : Isometry (f.comp c).base := hf.comp hc
  obtain ⟨σ, he⟩ := (f.comp c).exists_map_label hfc τ
  have he' (x) : c.bar (σ (υ.1 x)) = algebraMap K _ x := by
    apply f.bar.injective
    rw [f.commutes]
    exact he (f.base x)
  let b := finBasis (QpBar p) X
  obtain ⟨⟨w, M, hM⟩, hw⟩ := h.htFrame c hc υ σ he' b
  change _ = X.localHT υ
  rw [hw w M hM]
  refine (h'.htFrame (f.comp c) hfc τ σ he b).2 w M ⟨hM.1, ?_⟩
  have ht : Filter.Tendsto f.galMap (nhds 1) (nhds 1) :=
    (f.galMap.map_one ▸ f.galMap.continuous.tendsto 1)
  filter_upwards [ht.eventually hM.2] with g hg
  rw [ClosureHom.comp_galMap_apply]
  rw [cycloQ_galMap] at hg
  exact hg

omit [PeriodRings] [GeoFrameAPI] in
private lemma map_basis {k l : Type} [Field k] [Field l] {G : Type} [Group G] (V : FRep k G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) (f : k →+* l) :
    ∃ b' : Basis ι l (V.map f), ∀ g, (V.map f).toMatrix b' g = (V.toMatrix b g).map f := by
  let := f.toAlgebra
  exact ⟨_, DFunLike.congr_fun (V.toMatrix_baseChange b l)⟩

lemma map (γ : Gp p) (τ : PEmbedding p K)
    (h : X.LocalGeometric) (h' : (X.map γ.toRingHom).LocalGeometric) :
    (X.map γ.toRingHom).localHT (τ.map γ) = X.localHT τ := by
  refine withChoice (τ.map γ) fun c hc σ he => ?_
  let b := finBasis (QpBar p) X
  obtain ⟨⟨w, M, hM⟩, hw⟩ := h.htFrame c hc τ (σ * γ) he b
  obtain ⟨b', hb⟩ := map_basis X b γ.toRingHom
  rw [hw w M hM]
  refine (h'.htFrame c hc _ σ he b').2 w M ⟨hM.1, ?_⟩
  filter_upwards [hM.2] with g hg
  rw [hb]
  exact hg

open Filter Topology

lemma scalar (h : X.LocalGeometric) (n : ℤ)
    (hρ : ∀ᶠ g in 𝓝 1, X.ρ g = cycloPow K p n g • LinearMap.id)
    (τ : PEmbedding p K) :
    X.localHT τ = Multiset.replicate X.dim n := by
  refine withChoice τ fun c hc σ he => ?_
  let b := finBasis (QpBar p) X
  rw [(h.htFrame c hc τ σ he b).2 (fun _ => n) 1]
  · simp [FRep.dim]
  refine ⟨isUnit_one, ?_⟩
  filter_upwards [hρ] with g hg
  have h1 : c.galMap g • (1 : Matrix (Fin (finrank (QpBar p) X)) (Fin (finrank (QpBar p) X)) (Cp p)) = 1 := by
    ext i j
    by_cases e : i = j
    · subst j; simp
    · simp [e]
  rw [toMatrix_apply, hg, map_smul, LinearMap.toMatrix_id, h1, mul_one, one_mul]
  have hcoeff (x : ℚ_[p]) :
      coeff σ (algebraMap _ _ x) = algebraMap _ _ x := by
    change algebraMap _ _ (σ (algebraMap _ _ x)) = _
    rw [σ.commutes, ← IsScalarTower.algebraMap_apply]
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, cycloPowOver_apply', map_zpow₀, hcoeff, diagonal, Matrix.diagonal_apply_eq]
  · simp [diagonal, e]

variable [GeoLocalClosure K p]

lemma tate (n : ℤ) (τ : PEmbedding p K) :
    (tateLine K p n).localHT τ = {n} := by
  rw [scalar (localGeometric_tateLine n) n (.of_forall fun _ => rfl)]
  have : (tateLine K p n).dim = 1 := by
    change finrank (QpBar p) (QpBar p) = _
    simp
  simp [this]

lemma openKer (h : X.OpenKer) (τ : PEmbedding p K) :
    X.localHT τ = Multiset.replicate X.dim 0 := by
  apply scalar h.localGeometric
  filter_upwards [h.eventually] with g hg
  rw [hg, cycloPowOver_apply', zpow_zero, one_smul]
  rfl

end OAI.NumberTheory.Langlands.HTFrame
