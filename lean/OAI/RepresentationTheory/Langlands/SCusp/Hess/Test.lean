module

import OAI.NumberTheory.Langlands.MGL.Congruence
public import OAI.RepresentationTheory.Langlands.SCusp.Hess.Mellin
public import OAI.RepresentationTheory.Langlands.SCusp.Hess.RowSlice
import OAI.MeasureTheory.Langlands.HaarProb

/-!
# A primal rank-one test
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure FiniteRS BZ MGL Filter _root_.Topology
open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}
  [MeasurableSpace K] [BorelSpace K] {d : ℕ}

local notation "G" => MGL 1 K
local notation "V" => Fin 1 → K

omit [MeasurableSpace K] [BorelSpace K] [LocalFld K] [IsUltrametricDist K] in
private lemma op_last : IsOpenEmbedding (lastRow : G → V) := by
  let e : Matrix (Fin 1) (Fin 1) K ≃ₜ V := {
    toFun := fun x => x 0
    invFun := fun r => Matrix.of fun _ j => r j
    left_inv := fun x => by ext i j; fin_cases i; rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have : (lastRow : G → V) = e ∘ Units.val := by
    ext g i
    exact lastRow_apply (n := 0) g i
  rw [this]
  exact e.isOpenEmbedding.comp isOpenEmbedding_matrix_val

omit [IsUltrametricDist K] in
public lemma isMeasure_rank_one (μ : Measure G) [μ.IsHaarMeasure] : IsMeasure μ := by
  have eq (g : unip 1 K) : g.val = 1 := by
    ext i j
    exact mem_unip.mp g.property (by simp)
  have : Subsingleton (unip 1 K) := ⟨fun g h => Subtype.ext ((eq g).trans (eq h).symm)⟩
  refine ⟨inferInstance, haarProb _, μ, inferInstance,
    inferInstance, ⟨?_⟩⟩
  intro f _
  simp [eq]

private lemma primalTest (μ : Measure G) [μ.IsHaarMeasure] {W : MGL (1+d) K → ℂ}
    (hw : IsLocallyConstant W) (hne : W 1 ≠ 0) :
    ∃ Φ : V → ℂ, IsLocalSB Φ ∧ (∀ y, Φ y ≠ 0 → ‖y 0 - 1‖ < 1) ∧
      ∃ c ≠ 0, ∀ s, ∫ g, primal W 1 Φ s g ∂μ = c := by
  let e := embedUL (R := K) (Nat.le_add_right 1 d)
  have hw' : IsLocallyConstant (W ∘ e) := hw.comp_continuous (continuous_embedUL _)
  have ht : ∀ᶠ g : G in 𝓝 1, W (e g) = W 1 ∧ dg g = 0 ∧ ‖lastRow g 0 - 1‖ < 1 := by
    have hc : Continuous fun g : G => ‖lastRow g 0 - 1‖ :=
      (((continuous_apply _).comp op_last.continuous).sub continuous_const).norm
    have hh : ‖lastRow (1:G) 0 - 1‖ < 1 := by
      rw [lastRow_apply (n := 0)]
      simp
    filter_upwards [hw'.eventually_eq 1, lc_dg.eventually_eq (1:G),
      hc.continuousAt.eventually (gt_mem_nhds hh)]
    simp [dg_one]
    grind
  obtain ⟨m,-,hm⟩ := (basis_congrK 1 K).mem_iff.mp ht
  let S : Set G := congrK 1 K m
  let T := lastRow '' S
  have hc : IsCompact S := isCompact_congrK _ _ _
  have ho : IsOpen S := isOpen_congrK _ _ _
  have tc : IsCompact T := hc.image op_last.continuous
  have top : IsOpen T := op_last.isOpenMap _ ho
  refine ⟨T.indicator 1, Or.inl ⟨?_, .intro tc fun _ h => Set.indicator_of_notMem h _⟩,
    ?_, μ.real S • W 1, smul_ne_zero ?_ hne, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases h : x ∈ T
    · filter_upwards [top.mem_nhds h] with y hy
      simp [hy,h]
    · filter_upwards [tc.isClosed.isOpen_compl.mem_nhds h] with y hy
      simp [show y ∉ T from hy,h]
  · intro y hy
    have : y ∈ T := by_contra fun h => hy (Set.indicator_of_notMem h _)
    obtain ⟨g,hg,rfl⟩ := this
    exact (hm hg).2.2
  · exact (ENNReal.toReal_pos (ho.measure_pos μ ⟨1, (congrK _ _ _).one_mem⟩).ne'
      hc.measure_lt_top.ne).ne'
  intro s
  rw [← setIntegral_const, ← integral_indicator ho.measurableSet]
  congr 1
  ext g : 1
  have : lastRow g ∈ T ↔ g ∈ S := op_last.injective.mem_set_image
  by_cases hg : g ∈ S
  · obtain ⟨hw,hg',-⟩ := hm hg
    simp [primal,this.mpr hg,hg, nu_dg,hg',show embedUL _ g = e g from rfl, hw]
  · simp [primal,this.not.mpr hg,hg]

omit [IsUltrametricDist K] in
private lemma shift (ψ : AddCharacter K) (Φ : V → ℂ)
    (hΦ : ∀ y, Φ y ≠ 0 → ‖y 0 - 1‖ < 1)
    (c : K) (hc : ∀ z, ‖z‖ < 1 → ψ (z*c) = 1) (a : K) :
    ψ.fourierVec Φ (fun _ => a+c) = ψ.fourierVec Φ (fun _ => a) * ψ c := by
  rw [AddCharacter.fourierVec, AddCharacter.fourierVecWith, AddCharacter.fourierVecWith,
    ← integral_mul_const]
  congr 1
  ext x : 1
  by_cases hx : Φ x = 0
  · simp [hx]
  have e : x 0 * (a + c) = x 0 * a + c + (x 0 - 1)*c := by ring
  simp [dotProduct,e, AddCharacter.map_add, hc _ (hΦ x hx)]
  ring

variable {L : Type} [AddCommGroup L] [TopologicalSpace L] [CompactSpace L]
  {H : Subgroup (MGL n K)} {t : L →ₜ+ Matrix (Fin n) (Fin n) K}

omit [MeasurableSpace K] [BorelSpace K] [CompactSpace L] in
private lemma dg_zero (chart : Chart H t) (x : L) (g : MGL n K) (hg : g.val = 1 + t x) :
    dg g = 0 := by
  have h : g ∈ H := by
    obtain ⟨a,ha,ha'⟩ := chart.inwards x
    rwa [Units.ext (hg.trans ha'.symm)]
  obtain ⟨b,hb,hmax⟩ := chart.compact.exists_isMaxOn ⟨1,H.one_mem⟩ lc_dg.continuous.continuousOn
  have h1 : dg (b*g) ≤ dg b := hmax (H.mul_mem hb h)
  have h2 : dg (b*g⁻¹) ≤ dg b := hmax (H.mul_mem hb (H.inv_mem h))
  simp only [dg_mul,dg_inv] at h1 h2
  omega

-- Rank n arbitrary > 1; substitute d in the proof.
public theorem chart_slice [Theory] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (ft : ∀ Φ : V → ℂ, IsLocalSB Φ → IsLocalSB (ψ.fourierVec Φ))
    {π τ : Irr K} (gp : π.Generic) (gt : τ.Generic) (hc : Cuspidal π.rep)
    {i : ℤ} (hi : (signedGamma ψ π τ).HasDegree (resCard K) i)
    (hn : 1 < n) (hp : π.rank = n) (ht : τ.rank = 1)
    (ht' : 1 ∈ Whittaker ψ⁻¹ (τ.repAt ht))
    {W : MGL n K → ℂ} (hw : W ∈ Whittaker ψ (π.repAt hp)) (hne : W 1 ≠ 0)
    (chart : Chart H t)
    (χ : AddChar L ℂ) (hχ : IsLocallyConstant χ)
    (eig : ∀ g x (h : MGL n K), h.val = 1 + t x → W (g * h) = χ x * W g) :
    ∃ Z : Matrix (Fin n) (Fin n) K, ord K Z.det = ↑(-i) ∧
      ∀ x, χ x = ψ ((t x * Z).trace) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hd : 0 < d := by omega
  let μ := matrixHaar 1 ψ.haar
  have : SFinite (dualMeasure ψ μ d) := by unfold dualMeasure μ; infer_instance
  obtain ⟨Φ,sb,hΦ,c,hne',hc'⟩ := primalTest μ (Whittaker_locallyConstant hw) hne
  have piv := Theory.pivot hψ gp gt (by decide) hp ht (isMeasure_rank_one μ)
  have p := (dual_slice_nonzero (piv.results hw ht' sb) (piv.results hw ht' (ft _ sb))
    hd hc hne' hc' hi).2
  simp only [Pi.one_apply, mul_one] at p
  obtain ⟨dr,hdr,h⟩ := row_nonzero ψ.haar W (ψ.fourierVec Φ) hd i p
  let S := fun g => if dg g = i then W g else 0
  have hs : ψ.IsWhittaker S := by
    intro u g
    simp [S,dg_mul,dg_unip u.property,Whittaker_isWhittaker hw u]
  obtain ⟨y,Z,hy,hZY,hZ⟩ := extract dr chart hψ hs χ hχ
    (fun g x h he => by simp [S,dg_mul,dg_zero chart x _ he,eig _ x _ he])
    (fun a => ψ.fourierVec Φ (fun _ => a)) (shift ψ Φ hΦ)
    (by_contra fun hn => h (integral_undef hn)) h
  refine ⟨Z,?_,hZ⟩
  have hdy : dg y = -i := by
    simp [S,dg_inv] at hy
    omega
  rw [ord_eq_ord.mpr hZY, ← hdy, dg, coe_ordInt (det y).ne_zero]
  rfl

end OAI.RepresentationTheory.Langlands.SCusp.Hess
