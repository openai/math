module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Probe
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Individual traces over a finite field
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

namespace Expansion

open Langlands

open Submodule

/-- Finitely many vectors lock the entire Gram configuration. -/
private theorem gram_lock {I T : Type} [Fintype I] {a : T → I → ℚ}
    (ha : span ℚ (Set.range a) = ⊤) :
    ∃ S : Finset T, ∀ b : T → I → ℚ, (∀ t u, a t ⬝ᵥ a u = b t ⬝ᵥ b u) →
      (∀ t ∈ S, a t = b t) → a = b := by
  classical
  have hfg : (span ℚ (Set.range a)).FG := ha.symm ▸ Module.Finite.fg_top
  obtain ⟨s, hs, e⟩ := (fg_span_iff_fg_span_finset_subset _).mp hfg
  choose t ht using fun v : s => hs v.property
  refine ⟨Finset.univ.image t, fun b hb he => ?_⟩
  funext u i
  suffices H : ∀ v ∈ span ℚ (s : Set (I → ℚ)), v ⬝ᵥ a u = v ⬝ᵥ b u by
    rw [← e, ha] at H
    simpa using H (Pi.single i 1) trivial
  intro v hv
  induction hv using span_induction with
  | mem v hv =>
    have h : a (t ⟨v, hv⟩) = v := ht ⟨v, hv⟩
    rw [← h, hb, he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_dotProduct, add_dotProduct, hx, hy]
  | smul _ _ _ hx => rw [smul_dotProduct, smul_dotProduct, hx]

variable (c : Expansion X)

theorem exists_iso (hs : V.Simple) (hv : V.IsSubquotient X) :
    ∃ i, V.Iso (c.U i) := by
  have h := (X.irr_mem_factors hs).mpr hv
  rw [c.iso.factors, FRep.factors_pi, Multiset.mem_sum] at h
  obtain ⟨i, _, h⟩ := h
  rw [FRep.copies, FRep.factors_pi, Multiset.mem_sum] at h
  obtain ⟨_, _, h⟩ := h
  rw [(c.simple i).factors, Multiset.mem_singleton] at h
  exact ⟨i, FRep.cl_eq_iff.mp (congrArg FRep.Irr.val h)⟩

private theorem lock {S : Set (FinPlace F)} (T : Finset (Query S)) (ι : AlgClosure ℚ →+* QpBar p)
    (hf : FiniteDimensional ℚ E) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧ E ≤ D ∧
      ∀ j : AlgClosure ℚ →+* QpBar p, (∀ x ∈ D, j x = ι x) →
        ∀ t ∈ T, c.probe ι t = c.probe j t := by
  classical
  let s := T.biUnion (fun t => t.2.coeffs)
  let D := IntermediateField.adjoin ℚ (s : Set (AlgClosure ℚ))
  have : FiniteDimensional ℚ D :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨E ⊔ D, inferInstance, le_sup_left, fun j hj t ht => ?_⟩
  have he : t.2.map j = t.2.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases h : t.2.coeff n = 0
    · simp [h]
    apply hj
    apply (le_sup_right : D ≤ E ⊔ D)
    exact IntermediateField.subset_adjoin _ _
      (Finset.mem_biUnion.mpr ⟨t, ht, Polynomial.coeff_mem_coeffs h⟩)
  funext i
  unfold probe test
  rw [he]

theorem individual [PNT.FrobeniusDensity] (G : Gram) (hr : X.Recognized ι E β) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧
      ∀ i, (c.U i).IntegralBound ι D β := by
  have hb := Bound.recognized hr
  let S := {v | X.BigGood v}
  have hS : S ∈ degreeOne F := c.ok.eventually_bigGood.degreeOne
  have hx : ∀ v ∈ S, X.BigGood v := fun _ hv => hv
  obtain ⟨T, hT⟩ := gram_lock (c.probe_span (ι := ι) hb hS hx)
  obtain ⟨D, hf, hE, hD⟩ := c.lock T ι hr.finite
  have all (j : AlgClosure ℚ →+* QpBar p) (hj : ∀ x ∈ D, j x = ι x) :
      c.probe (S := S) ι = c.probe j := by
    have hm := hr.integralBound c.ok.finitelyRamified
    have he : X.SameTrace ι X j :=
      hm.traceField.sameTrace_of_agree fun t ht => hj _ (hE ht)
    exact hT _ (c.probe_dot c G hx hx (Match.of_integralBound hm he)) (hD _ hj)
  refine ⟨D, hf, fun i => FRep.integralBound_iff.mpr
    ⟨hf, hr.nonneg, ?_, FRep.traceGrowth_of_roots ?_⟩⟩
  · filter_upwards [hS] with v hv
    refine descent_of_embeddings fun j hj =>
      c.pair_single c hb (⟨v, hv⟩ : S) hv fun f => ?_
    rw [all j hj]
  · filter_upwards [hS] with v hv
    exact fun t ht => hb v hv t (Multiset.mem_of_le ((c.embeds i).roots_le _) ht)

include c

theorem subquotient [PNT.FrobeniusDensity] (G : Gram) (hr : X.Recognized ι E β)
    (hv : V.IsSubquotient X) :
    ∃ D, V.IntegralBound ι D β := by
  obtain ⟨D, hf, hD⟩ := c.individual G hr
  refine ⟨D, ?_⟩
  have hs := (c.ok.of_subquotient hv).semisimple
  revert hv
  apply hs.induction
  · exact fun _ _ e ih h => (ih (e.isSubquotient.trans h)).iso e
  · exact fun _ => (FRep.integralBound_zero F ι D).mono hr.nonneg
  · intro A B ha _ ih h
    obtain ⟨i, e⟩ := c.exists_iso ha ((FRep.ses_prod ..).embeds.isSubquotient.trans h)
    apply ((hD i).iso e.symm).prod (ih ?_)
    exact ((FRep.ses_prod ..).embeds.trans (FRep.prod_comm ..).embeds).isSubquotient.trans h

end Expansion

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
