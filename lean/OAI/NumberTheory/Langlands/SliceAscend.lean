module

public import OAI.NumberTheory.Langlands.SliceHaar
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.ContactTransport
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.SecondCountable
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-! Transport the rational slice-Haar formula to field stabilizers. -/

public section
namespace OAI.NumberTheory.Langlands.LocalArc

open _root_.MeasureTheory Set TimeGroup
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {w : FinPlace E}
  {P : Prolong K ι v} {Q : Prolong K ι' w} (b : LocalArc P Q)
  {j j' : ℕ+} {d e : ℕ}

theorem primeSlice_comap
    (hn : absDegree w.Comp = e*d * absDegree v.Comp)
    (hd : w.logNorm = d * v.logNorm) (hj : (j : ℕ) = d * j') :
    Q.primeSlice j' = e • (P.primeSlice j).comap b.map := by
  have ht : primeTimeK (v,j) = primeTimeK (w,j') := by
    change (↑(j : ℕ) : ℝ) * v.logNorm = (j' : ℕ) * w.logNorm
    rw [hj,hd]
    push_cast
    ring
  have hsc : (ENNReal.ofReal w.logNorm)⁻¹ * ↑(e*d) = (e : ℝ≥0∞) * (ENNReal.ofReal v.logNorm)⁻¹ := by
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr w.logNorm_pos).ne' (by finiteness)).mp
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr w.logNorm_pos).ne' (by finiteness),
      hd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Nat.cast_mul, one_mul]
    calc
      _ = (e : ℝ≥0∞) * d * (ENNReal.ofReal v.logNorm * (ENNReal.ofReal v.logNorm)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr v.logNorm_pos).ne' (by finiteness), mul_one]
      _ = _ := by ac_rfl
  ext s hs
  have hi := b.map_isOpenEmbedding.measurableEmbedding
  have hP : MeasurableEmbedding (Subtype.val : P.D → _) :=
    MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet
  have hQ : MeasurableEmbedding (Subtype.val : Q.D → _) :=
    MeasurableEmbedding.subtype_coe Q.D.isClosed'.measurableSet
  rw [Measure.smul_apply, hi.comap_apply, Prolong.primeSlice, Prolong.primeSlice, ht,
    Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hs, Measure.restrict_apply (hi.measurableSet_image' hs),
    hQ.comap_apply,
    hP.comap_apply,
    b.fieldContact_comap hn, Measure.smul_apply,
    b.a.map_isOpenEmbedding.measurableEmbedding.comap_apply, image_image,
    ← image_inter_preimage, image_image]
  rw [nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hsc, mul_assoc]
  have hr : tau Q.D = fun x => tau P.D (b.map x) := by
    ext x; simp [tau]
  simp only [hr, b.coe_map, ← preimage_preimage]

open LocalWeil WeilDegree

theorem primeSlice_haar [StabProjection K]
    (hn : absDegree w.Comp = e*d * absDegree v.Comp)
    (hd : w.logNorm = d * v.logNorm) (hj : (j : ℕ) = d * j')
    (hm : (degHaar _ (j' : ℕ)).map (LocalWeil.map b.g b.continuous) =
      e • (degHaar _ (j : ℕ)).restrict (range (LocalWeil.map b.g b.continuous)))
    (hp : (P.primeSlice j).map P.toWeil = degHaar _ (j : ℕ)) :
    (Q.primeSlice j').map Q.toWeil = degHaar _ (j' : ℕ) := by
  have hi := (isOpenEmbedding_map b.g b.continuous).measurableEmbedding
  apply hi.map_injective
  rw [Measure.map_map hi.measurable (map_continuous _).measurable,
      show LocalWeil.map b.g b.continuous ∘ Q.toWeil = P.toWeil ∘ b.map from
        funext (fun x => (b.toWeil_map x).symm),
      ← Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
      b.primeSlice_comap hn hd hj,
      Measure.map_smul _ (by fun_prop), b.map_isOpenEmbedding.measurableEmbedding.map_comap,
      Measure.map_smul _ (by fun_prop), hm, ← hp,
      Measure.restrict_map (map_continuous _).measurable hi.measurableSet_range,
      show range b.map = P.toWeil ⁻¹' range (LocalWeil.map b.g b.continuous) from
        Set.ext (fun z => b.mem_range_map_iff_toWeil z)]

end OAI.NumberTheory.Langlands.LocalArc
end

/-! Ascend the tower. -/

public section
namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

open _root_.MeasureTheory Langlands.WeilDegree

/-- Input Haar comparison for Weil degree subgroups. -/
@[expose] def DegreeAscend : Prop :=
  ∀ (U W : Type) [Group U] [TopologicalSpace U] [WeilDegree U] [T2Space U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [Group W] [TopologicalSpace W] [WeilDegree W] [T2Space W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (f : W →ₜ* U) (_ : Topology.IsOpenEmbedding f) (hf : Compatible f.toMonoidHom)
    (e : ℕ), f.toMonoidHom.range.index = e * hf.d → ∀ j : ℤ,
    (degHaar W j).map f = e • (degHaar U (hf.d * j)).restrict (Set.range f)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [StabProjection K]

theorem FundamentalCurve.slices_of_rat (asc : DegreeAscend)
    (hp : ∀ {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) (i : ℕ+),
      (P.primeSlice i).map P.toWeil = degHaar _ (i : ℕ)) :
    SliceHaar K := by
  constructor
  intro F _ _ ι w Q j
  let v := w.restrict (algebraMap ℚ F)
  let P : Prolong K (.id ℚ) v := Classical.ofNonempty
  obtain ⟨b,-⟩ := LocalArc.exists_mapBar P Q (algebraMap ℚ F) rfl
  have hc := LocalWeil.compatible_map b.g b.continuous
  let i : ℕ+ := ⟨hc.d * j, Nat.mul_pos hc.d_pos j.pos⟩
  let := normedAlgebraOfIsometry b.g.base (b.g.base.isometry_of_continuous_local b.continuous)
  have he : Module.finrank v.Comp w.Comp = ramIndex v.Comp w.Comp * hc.d := by
    rw [LocalWeil.compatible_map_d, ramIndex_mul_resDegree]
  apply b.primeSlice_haar (d := hc.d) (e := ramIndex v.Comp w.Comp) _ _ rfl _ (hp P i)
  · rw [← he, mul_comm, absDegree_mul_finrank]
  · have h := hc.q_eq
    rw [LocalWeil.q_eq, LocalWeil.q_eq, FinPlace.resCard_comp, FinPlace.resCard_comp] at h
    rw [FinPlace.logNorm, h, Nat.cast_pow, Real.log_pow]
    rfl
  · rw [asc _ _ _ (LocalWeil.isOpenEmbedding_map ..) hc (ramIndex v.Comp w.Comp)]
    · simp [i]
    · rw [LocalWeil.index_map]
      exact he

end OAI.NumberTheory.Langlands
end
