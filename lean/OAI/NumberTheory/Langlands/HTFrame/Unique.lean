module

public import OAI.NumberTheory.Langlands.HTFrame.FrameBasic
public import OAI.NumberTheory.Langlands.HTFrame.Graded
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.FRep.LocalBasic

/-!
# Frames, intertwiners and Tate's theorem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame

open ArithmeticGeometry.Langlands

open Filter Topology

variable {p : ℕ} [Fact p.Prime]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable [Sen.TateH0]

lemma graded_of_twist {u : ι → ℤ} {v : κ → ℤ} {A : Matrix κ ι (Cp p)}
    (h : ∀ᶠ g : Gp p in 𝓝 1,
      diagonal v (algebraMap ℚ_[p] (Cp p) (cycloQ ℚ_[p] p g)) * (g • A) =
      A * diagonal u (algebraMap ℚ_[p] (Cp p) (cycloQ ℚ_[p] p g))) :
    Graded v u A := by
  obtain ⟨E, he, hH⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  intro i j hij
  apply Sen.TateH0.twist E.fixingSubgroup_isOpen (sub_ne_zero.mpr hij)
  rintro ⟨g, hg⟩
  change cycloQ ℚ_[p] p g ^ _ • (g • A i j) = _
  rw [Algebra.smul_def, map_zpow₀, zpow_sub₀ (by simpa using cycloQ_ne_zero p g)]
  rw [div_mul_eq_mul_div, div_eq_iff (zpow_ne_zero _ (by simpa using cycloQ_ne_zero p g))]
  have he := Matrix.ext_iff.mpr (hH hg) i j
  rwa [diagonal, diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at he

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {c : ClosureHom ℚ_[p] K} {σ : Gp p}
  {S : AbsGal K → Matrix ι ι (QpBar p)} {T : AbsGal K → Matrix κ κ (QpBar p)}
  {u : ι → ℤ} {v : κ → ℤ}
  {X : Matrix ι ι (Cp p)} {Y : Matrix κ κ (Cp p)}

omit [LocalFld K] [DecidableEq ι] [DecidableEq κ] [Sen.TateH0] in
private lemma eventually_fixed (c : ClosureHom ℚ_[p] K) (σ : Gp p)
    (A : Matrix κ ι (QpBar p)) :
    ∀ᶠ g : AbsGal K in 𝓝 1,
      c.galMap g • A.map (coeff σ) = A.map (coeff σ) := by
  have ht : Tendsto c.galMap (𝓝 1) (𝓝 1) := by simpa using c.galMap.continuous.tendsto 1
  simp only [← Matrix.ext_iff, eventually_all, Matrix.smul_apply, Matrix.map_apply]
  intro i j
  have h : ∀ᶠ g : Gp p in 𝓝 1, g (σ (A i j)) = σ (A i j) :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) _).mem_nhds (Subgroup.one_mem _)
  filter_upwards [ht.eventually h] with g hg
  change c.galMap g • algebraMap _ _ (σ (A i j)) = _
  rw [Cp.smul_algebraMap]
  exact congrArg (algebraMap _ _) hg

lemma IsFrame.graded (hx : IsFrame c σ S u X) (hy : IsFrame c σ T v Y)
    (hc : Isometry c.base) (A : Matrix κ ι (QpBar p))
    (hA : ∀ g, A * S g = T g * A) :
    Graded v u (changeFrame hx.1.unit hy.1.unit (A.map (coeff σ))) := by
  have le : 𝓝 1 ≤ Filter.map c.galMap (𝓝 1) := by
    simpa using (c.isOpenEmbedding_galMap (c.finite_of_padic hc)).isOpenMap.nhds_le 1
  apply graded_of_twist
  apply Filter.Eventually.filter_mono le
  rw [eventually_map]
  filter_upwards [hx.2, hy.2, eventually_fixed c σ A] with g hxg hyg hg
  rw [cycloQ_galMap]
  exact changeFrame_intertwine hx.1.unit hy.1.unit
    (MulSemiringAction.toRingHom _ (Cp p) (c.galMap g)) hxg hyg
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hA]) hg

lemma IsFrame.weights (hx : IsFrame c σ S u X)
    {w : ι → ℤ} {Z : Matrix ι ι (Cp p)} (hz : IsFrame c σ S w Z)
    (hc : Isometry c.base) :
    Finset.univ.val.map u = Finset.univ.val.map w := by
  have h := hz.graded hx hc 1 (by simp)
  rw [Matrix.map_one] at h
  · exact h.weights (changeFrame hx.1.unit hz.1.unit 1)
      (by rw [changeFrame_mul, Matrix.one_mul, changeFrame_one])
      (by rw [changeFrame_mul, Matrix.one_mul, changeFrame_one])
  all_goals simp

open Module FRep

variable [IsUltrametricDist K] [PeriodRings] [GeoFrameAPI] [GeoLocalClosure K p]
  {U V W : FRep (QpBar p) (AbsGal K)}

lemma ses (e : U.SES V W) (h : V.LocalGeometric) (τ : PEmbedding p K) :
    V.localHT τ = U.localHT τ + W.localHT τ := by
  refine withChoice τ fun c hc σ he => ?_
  obtain ⟨hU, hW⟩ := e.localGeometric h
  let a := finBasis (QpBar p) U
  let b := finBasis (QpBar p) V
  let d := finBasis (QpBar p) W
  obtain ⟨⟨u, X, hx⟩, hu⟩ := hU.htFrame c hc τ σ he a
  obtain ⟨⟨v, Y, hy⟩, hv⟩ := h.htFrame c hc τ σ he b
  obtain ⟨⟨w, Z, hz⟩, hw⟩ := hW.htFrame c hc τ σ he d
  rw [hu u X hx, hv v Y hy, hw w Z hz]
  obtain ⟨i, j, hij⟩ := e
  exact (((traceSplit_of_shortExact a b d hij).map (coeff σ)).change
    hx.1.unit hy.1.unit hz.1.unit).weights
      (hx.graded hy hc _ (intertwine_hom a b i))
      (hy.graded hz hc _ (intertwine_hom b d j))

end OAI.NumberTheory.Langlands.HTFrame
