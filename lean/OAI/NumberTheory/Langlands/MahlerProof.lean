module

public import OAI.NumberTheory.Langlands.HasMahler.Mahler
public import OAI.NumberTheory.Langlands.MGL.RowVolume
import OAI.NumberTheory.Langlands.VecHeight
import OAI.NumberTheory.Langlands.FastGL
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.ValCompact
import OAI.NumberTheory.Langlands.AdeleStrongApproximation
import OAI.MeasureTheory.Langlands.LatticeDomain.StrictDomain
import OAI.NumberTheory.Langlands.AdelicScale
import OAI.NumberTheory.Langlands.MGL.Unimodular
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.AdelicRational

/-!
# Mahler compactness criterion via packing

For each axis choose a box of large volume using many small translates
separated along that axis. Two points coincide modulo the lattice. When
the lattice avoids a given neighborhood of zero, the two points are from
different small translates; their difference is nearly axial. Thus obtain
a rational basis whose image is in a bounded set and archimedean projection
diagonally dominant.
-/

noncomputable section

open OAI.Analysis.Langlands OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.MahlerProof

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology
open Langlands.MGL
open scoped Langlands.FastGL

open Set Matrix
open scoped Pointwise ENNReal

section Box

variable {n : ℕ} {A : Type} [CommRing A] (e : A →+* ℂ)

local notation "V" => Fin n → A

def Axis (i : Fin n) (v : V) : Prop :=
  ∑ j ∈ Finset.univ.erase i, ‖e (v j)‖ < ‖e (v i)‖

lemma not_axis_zero (i : Fin n) : ¬ Axis e i (0 : V) := by simp [Axis]

lemma axis_of_small (i : Fin n) {v : V} {m : ℤ} (hm : m ≠ 0)
    (hv : ∑ j, ‖e (v j)‖ < 1) :
    Axis e i (Pi.single i (m : A) + v) := by
  have hn : 1 ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm
  rw [← Finset.univ.sum_erase_add _ (Finset.mem_univ i)] at hv
  unfold Axis
  simp only [Pi.add_apply]
  rw [Finset.sum_congr (g := fun j => ‖e (v j)‖) rfl, Pi.single_eq_same, map_add, map_intCast]
  · have := norm_sub_le ((m : ℂ) + e (v i)) (e (v i))
    rw [add_sub_cancel_right] at this
    linarith
  · intro j hj
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, zero_add]

variable [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
  [IsTopologicalAddGroup A]

lemma box (he : Continuous e)
    [MeasurableSpace (Fin n → A)] [BorelSpace (Fin n → A)]
    (μ : Measure (Fin n → A)) [μ.IsAddHaarMeasure]
    {b : ℝ≥0∞} (hb : b ≠ ⊤) {U : Set (V)} (hU : U ∈ 𝓝 0) (i : Fin n) :
    ∃ s : Set (V), IsCompact s ∧ b < μ s ∧ ∀ v ∈ s - s, v ∈ U ∨ Axis e i v := by

  have hc : Continuous fun v : V => ∑ j, ‖e (v j)‖ :=
    continuous_finsetSum _ fun j _ => (he.comp (continuous_apply j)).norm
  have ht : Tendsto (fun p => p.1 - p.2) (𝓝 ((0 : V), (0 : V))) (𝓝 0) := by
    simpa using (continuous_sub.tendsto ((0 : V), (0 : V)))
  obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp
    (ht (inter_mem hU (hc.continuousAt (gt_mem_nhds (a := 1) (by simp)))))
  obtain ⟨w, hw, hwo, hw0⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  obtain ⟨K, hK, hK0, hKw⟩ := exists_compact_subset hwo hw0
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt
    (Measure.measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp hK0)).ne' hb
  let t (k : Fin N) := (Pi.single i (k.val : A) : V) +ᵥ K
  have hk (k) : IsCompact (t k) := hK.vadd _
  have ht' {k l} {x y} (hx : x ∈ t k) (hy : y ∈ t l) :
      (k = l ∧ x - y ∈ U) ∨ Axis e i (x - y) := by
    obtain ⟨a, ha, rfl⟩ := mem_vadd_set.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_vadd_set.mp hy
    obtain ⟨hu', hs'⟩ := h (a := (a,b)) ⟨(hw (hKw ha)).1, (hw (hKw hb)).2⟩
    rw [vadd_eq_add, vadd_eq_add, add_sub_add_comm]
    rcases eq_or_ne k l with rfl | hne
    · rw [sub_self, zero_add]
      exact .inl ⟨rfl, hu'⟩

    · have hn : (k.val : ℤ) - l.val ≠ 0 := by omega
      right
      simpa only [Int.cast_sub, Int.cast_natCast, Pi.single_sub] using axis_of_small e i hn hs'
  have hd : Pairwise (Function.onFun Disjoint t) := by
    intro k l hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    rcases ht' hx hx' with h | h
    · exact hne h.1
    · rw [sub_self] at h
      exact not_axis_zero e i h
  refine ⟨⋃ k, t k, isCompact_iUnion hk, ?_, ?_⟩
  · rw [measure_iUnion hd (fun k => (hk k).measurableSet)]
    simpa [t, measure_vadd] using hN
  · rintro v ⟨x, hx, y, hy, rfl⟩
    obtain ⟨_, hx⟩ := mem_iUnion.mp hx
    obtain ⟨_, hy⟩ := mem_iUnion.mp hy
    exact (ht' hx hy).imp_left And.right

end Box

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "V" => Fin n → Adele F
local notation "ι" => algebraMap F (Adele F)

-- Blichfeldt step as in `Adele.minkowski`, here with a covolume bound.
lemma overlap (R : ℝ) (μ : Measure (V)) [μ.IsAddHaarMeasure] :
    ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ g : G, |(logDet g).toAdd| ≤ R →
      ∀ s : Set (V), IsCompact s → b < μ s →
        ∃ x : Fin n → F, x ≠ 0 ∧ (g⁻¹).val *ᵥ (ι ∘ x) ∈ s - s := by
  obtain ⟨D, fd, -, cD⟩ := LatticeDomain.exists_domain (Adele.latticePi F (Fin n)) μ
  let e := Adele.latticePiEquiv F (Fin n)
  have := countable_numberField F
  have := e.surjective.countable
  refine ⟨ENNReal.ofReal (Real.exp R) * μ D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((measure_mono subset_closure).trans_lt cD.measure_lt_top).ne, ?_⟩
  intro g hg s hs hμ
  have J := jacobian_mulVec μ g⁻¹
  let a := detNorm g⁻¹
  have ha : 0 < a := detNorm_pos _
  have hb : a ≤ Real.exp R := by
    rw [← Real.exp_log ha, Real.exp_le_exp]
    change (logDet g⁻¹).toAdd ≤ R
    rw [map_inv]
    exact neg_le.mp (abs_le.mp hg).1
  obtain ⟨x, hx, y, hy, z, hz, eq⟩ := fd.exists_ne_zero_vadd_eq
    (J.emb.measurable hs.measurableSet).nullMeasurableSet (by
      rw [J.preimage]
      by_contra! h
      apply hμ.not_ge
      calc
        μ s = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * μ s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
            ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hb) h)
  obtain ⟨ξ, rfl⟩ := e.surjective z
  refine ⟨ξ, (by rintro rfl; exact hz (map_zero e)), _, hy, _, hx, ?_⟩
  have : y - x = ι ∘ ξ :=
    (sub_eq_iff_eq_add.mpr eq.symm).trans (Adele.latticePiEquiv_val ..)
  rw [← this, mulVec_sub]

lemma proper (R : ℝ) (C : Set (Matrix (Fin n) (Fin n) (Adele F))) (hc : IsCompact C) :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, g.val ∈ C → |(logDet g).toAdd| ≤ R → g ∈ K := by
  have hd := Idele.isCompact_val_modulus (hc.image continuous_id.matrix_det)
    (logEquiv.symm (.ofAdd (-R)))
  let f (p : Matrix (Fin n) (Fin n) (Adele F) × Idele F) :=
    (p.1, MulOpposite.op ((p.2⁻¹).val • p.1.adjugate))
  have hf : Continuous f := continuous_fst.prodMk
    (MulOpposite.opHomeomorph.continuous.comp
      ((Units.continuous_val.comp continuous_snd.inv).smul continuous_fst.matrix_adjugate))
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hc.prod hd).image hf), fun g hg h => ?_⟩
  let d := Matrix.GeneralLinearGroup.det g
  refine ⟨(g.val,d), ⟨hg, ⟨_,hg,rfl⟩, ?_⟩, Prod.ext rfl (congrArg MulOpposite.op ?_)⟩
  · change Real.exp (-R) ≤ detNorm g
    rw [← Real.exp_log (detNorm_pos _), Real.exp_le_exp]
    exact (abs_le.mp h).1
  · change (d⁻¹).val • g.val.adjugate = (g⁻¹).val
    rw [← Units.inv_mul_cancel_left g ((d⁻¹).val • _), Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, show g.val.det = d.val from rfl, Units.inv_mul d, one_smul, mul_one]

lemma mahler
    {U : Set (V)} (hU : U ∈ 𝓝 0) (R : ℝ) :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, |(logDet g).toAdd| ≤ R →
      (∀ x : Fin n → F, x ≠ 0 → (g⁻¹).val *ᵥ (ι ∘ x) ∉ U) →
      ∃ γ : MGL n F, rat γ * g ∈ K := by
  obtain ⟨v⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
  let e := v.compEmbedding.comp (Adele.eval v.toPlace).toRingHom
  have he : Continuous e :=
    v.isometry_compEmbedding.continuous.comp (Adele.continuous_eval v.toPlace)

  let μ : Measure (V) := Measure.addHaar
  obtain ⟨b, hb, ho⟩ := overlap n F R μ
  choose s hs hb haxis using box e he μ hb hU
  let m (v : Fin n → V) := Matrix.of fun i j => v j i
  have hm : Continuous m :=
    continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
  have hs' (j) : IsCompact (s j - s j) := by rw [sub_eq_add_neg]; exact (hs j).add (hs j).neg
  obtain ⟨K, hK, hp⟩ := proper n F R _ ((isCompact_univ_pi hs').image hm)
  refine ⟨K⁻¹, hK.inv, fun g hg h => ?_⟩
  choose x hx hmem using fun i => ho g hg (s i) (hs i) (hb i)
  let y (i) := (g⁻¹).val *ᵥ (ι ∘ x i)
  have hy (i) : Axis e i (y i) :=
    (haxis i _ (hmem i)).resolve_left (h _ (hx i))
  let X := Matrix.of fun i j => x j i
  have hm' : m y = (g⁻¹).val * (ι).mapMatrix X := rfl
  have hd : e (m y).det ≠ 0 := by
    rw [e.map_det]
    exact det_ne_zero_of_sum_col_lt_diag fun i => hy i
  have hd' : X.det ≠ 0 := by
    intro hz
    rw [hm', det_mul, ← (ι).map_det, hz, map_zero, mul_zero, map_zero] at hd
    exact hd rfl
  let γ := GeneralLinearGroup.mkOfDetNeZero X hd'
  refine ⟨γ⁻¹, ?_⟩
  rw [Set.mem_inv, map_inv, _root_.mul_inv_rev, inv_inv]
  refine hp _ ⟨y, fun i _ => hmem i, hm'⟩ ?_
  rw [map_mul, logDet_rat, mul_one, map_inv]
  change |-(logDet g).toAdd| ≤ R
  rw [abs_neg]
  exact hg

end OAI.NumberTheory.Langlands.MahlerProof

public section

namespace OAI.NumberTheory.Langlands

open Matrix Langlands.MGL Set Filter Topology

theorem hasMahler : HasMahler where
  compact_columns := MahlerProof.mahler _ _

namespace MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "V" => Fin n → Adele F

lemma eventually_rowVolume {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : V in 𝓝 0, RegularRow x → rowVolume x < δ := by
  let B := Adele.vecHeight (0 : V) + 1
  have hB : 0 < B := add_pos (Adele.vecHeight_pos _) zero_lt_one
  have harch (v : Place F) : ∀ᶠ x : V in 𝓝 0, rowSize (rowEval v x) ≤ 1 := by
    have hc : Continuous fun x : V => rowSize (rowEval v x) :=
      continuous_rowSize.comp (continuous_pi fun i =>
        (Adele.continuous_eval v).comp (continuous_apply i))
    exact hc.continuousAt.eventually
      (ge_mem_nhds (by change rowSize (0 : Fin n → v.Comp) < 1; simp))
  have hb : ∀ᶠ x : V in 𝓝 0, RegularRow x → rowVolume x < B := by
    filter_upwards [eventually_all.mpr (fun v : NumberField.InfinitePlace F =>
      harch v.toPlace), Adele.continuous_vecHeight.continuousAt.eventually
        (gt_mem_nhds (show Adele.vecHeight (0 : V) < B from lt_add_one _))]
        with x ha hx h
    refine lt_of_le_of_lt (h.placeProd.le (Adele.placeProd_vecHeight x) ?_) hx
    intro v
    cases v with
    | infinite v => exact (ha v).trans (one_le_vecSize _)
    | finite v =>
      rw [rowSize_eq_norm, vecSize_eq_norm]
      exact le_max_right ..
  let u := logEquiv.symm (.ofAdd (Real.log (B / δ)))
  let t := Idele.split F u
  have hc : Tendsto (fun x : V => t.val • x) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (continuous_const_smul (T := V) t.val).tendsto 0
  filter_upwards [hc.eventually hb] with x hx h
  specialize hx (h.smul t)
  rw [h.rowVolume_smul t, Idele.modulus_split] at hx
  change Real.exp (Real.log (B / δ)) * _ < B at hx
  rw [Real.exp_log (div_pos hB hδ), div_mul_eq_mul_div, div_lt_iff₀ hδ] at hx
  exact lt_of_mul_lt_mul_left hx hB.le

lemma compact_rows_nhds [NeZero n] {U : Set (V)} (hU : U ∈ 𝓝 0) (R : ℝ) :
    ∃ K : Set (MGL n (Adele F)), IsCompact K ∧ ∀ g : MGL n (Adele F),
      |(logDet g).toAdd| ≤ R →
      (∀ x : Fin n → F, x ≠ 0 → (algebraMap F (Adele F) ∘ x) ᵥ* g.val ∉ U) →
      ∃ γ : MGL n F, rat γ * g ∈ K := by
  have := hasMahler
  obtain ⟨K, hK, hk⟩ := HasMahler.compact_columns hU R
  refine ⟨_, hK.image continuous_contragredient, fun g hg h => ?_⟩
  have hg' : logDet (contragredient g) = (logDet g)⁻¹ := by
    rw [contragredient_apply, logDet_apply, detNorm_transpose, ← logDet_apply, map_inv]
  obtain ⟨γ, hγ⟩ := hk (contragredient g)
    (by simpa [hg'] using hg)
    (fun x hx => by
      change g.valᵀ *ᵥ _ ∉ U
      rw [mulVec_transpose]
      exact h x hx)
  exact ⟨contragredient γ, _, hγ, map_mul contragredient ..⟩

theorem compact_rows [NeZero n] (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (MGL n (Adele F)), IsCompact K ∧ ∀ g : MGL n (Adele F),
      |(logDet g).toAdd| ≤ R →
      (∀ x : Fin n → F, x ≠ 0 → δ ≤ rowVolume ((algebraMap F (Adele F) ∘ x) ᵥ* g.val)) →
      ∃ γ : MGL n F, rat γ * g ∈ K := by
  obtain ⟨K, hK, hk⟩ := compact_rows_nhds (n := n) (F := F) (eventually_rowVolume hδ) R
  refine ⟨K, hK, fun g hg h => hk g hg fun x hx hmem => (h x hx).not_gt ?_⟩
  exact hmem ((regularRow_rat hx).vecMul g)

end MGL
end OAI.NumberTheory.Langlands
