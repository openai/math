module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Bounds
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Recovery
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.TraceDense

/-!
# Recovery inputs from the effective good-prime theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open ArithmeticGeometry.Langlands Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

open Langlands.FRep

variable [PeriodRings] [GeoAPI] {X : FRep (QpBar p) (AbsGal F)}

private lemma tate_eff (h : X.Geometric) :
    ∃ n : ℕ, (X.tate n).Effective := by
  let S := ⋃ τ, {i | i ∈ X.ht τ}
  have fin : S.Finite := Set.finite_iUnion fun τ => by simp
  obtain ⟨k,hk⟩ := fin.bddBelow
  refine ⟨(-k).toNat,fun τ i hi => ?_⟩
  rw [h.ht_tate] at hi
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hi
  have le : k ≤ w := hk (Set.mem_iUnion.mpr ⟨τ,hw⟩)
  omega

variable [WeilHeightFacts]

omit [PeriodRings] [GeoAPI] in
private lemma eff_height
    (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ)) (b)
    (h : X.IntegralBound ι E b) : HeightCondition X.aFrobTrace (degreeOne F) := by
  obtain ⟨C,_,hc⟩ := h.bound
  exact (bound_height ι E h.finite 1 (by decide) C b (by simpa)).1

theorem converse [PNT.FrobeniusDensity]
    (good : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      (X : FRep (QpBar p) (AbsGal F)), X.Simple → X.Geometric → X.Effective →
      ∀ ι : AlgClosure ℚ →+* QpBar p, ∃ E b, X.IntegralBound ι E b) :
    Recovery where
  dense _ hs := PNT.FrobeniusDensity.dense_primeDensity hs
  combine _ _ := hc_combine
  arithmetic {F} _ _ {p} _ X s h := by
    obtain ⟨n,he⟩ := tate_eff h
    let i : AlgClosure ℚ →ₐ[ℚ] QpBar p := IsAlgClosed.lift
    obtain ⟨E,b,hb⟩ := good (X.tate n) (s.twist _) (h.tate _) he i.toRingHom
    refine (hc_mul (hc_inv_p n) (eff_height _ _ _ hb)).congr ?_
    filter_upwards [h.eventually_good.degreeOne] with v hv
    have nz : (v.q : QpBar p) ≠ 0 := by
      exact_mod_cast (show (v.q : ℝ) ≠ 0 by linarith [q2 v])
    simp only [aFrobTrace,tate,char_twist,cycloPow]
    rw [v.cycloPowOver_aFrob hv.ne,zpow_natCast,inv_mul_cancel_left₀ (pow_ne_zero _ nz)]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
