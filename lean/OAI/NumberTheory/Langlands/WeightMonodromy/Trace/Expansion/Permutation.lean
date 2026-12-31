module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Expansion.Individual
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Permutation
import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Permutation of simple constituents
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

variable (c : Expansion X) (d : Expansion Y)

private theorem wt_sq (a v) :
    (c.chorus a).rank ι v 1 = ∑ i : {i // a i ≠ 0}, c.wt i ^ 2 := by
  simp [rank, test, FRep.testRank_one, wt, pow_two]

section

variable [DecidableEq c.I]

private theorem rank_spike (i : c.I) (v) :
    (c.chorus (Pi.single i 1)).rank ι v 1 = c.wt i ^ 2 := by
  rw [wt_sq, Finset.sum_eq_single_of_mem ⟨i, by simp⟩ (Finset.mem_univ _)]
  intro j _ hj
  exact (j.property (Pi.single_eq_of_ne (fun h => hj (Subtype.ext h)) _)).elim

private theorem char_spike (i : c.I) : (c.chorus (Pi.single i 1)).char = (c.U i).char := by
  funext g
  rw [char_chorus, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

end

variable [PNT.FrobeniusDensity] (G : Gram) (J : RankJ)
include G J

private theorem cost {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    (hx : ∀ v ∈ S, X.BigGood v) (hy : ∀ v ∈ S, Y.BigGood v) (v : S)
    (hr : X.Recognized ι E β) (hb : Bound Y β)
    (i : c.I) (z : d.I → ℚ)
    (h : ∀ t : Query S, c.probe ι t i = d.probe ι' t ⬝ᵥ z) :
    c.wt i ^ 2 = ∑ j : {j // z j ≠ 0}, d.wt j ^ 2 := by
  classical
  have hl : SampleFilter (degreeOne F) := by
    refine ⟨{w | w.q = w.p.val}, _, SampleSet.of_degreeOne tendsto_natCast_atTop_atTop
      (fun _ hw => hw) (mem_inf_of_right (mem_principal_self _)), rfl⟩
  obtain ⟨D, _, hD⟩ := c.individual G hr
  have hm : Match ι ι' D β (degreeOne F) (c.chorus (Pi.single i 1)).char (d.chorus z).char := by
    rw [char_spike]
    apply Match.of_integralBound (hD i)
    filter_upwards [hS] with w hw
    exact c.pair_virtual d (Bound.recognized hr) hb (⟨w, hw⟩ : S) (hx _ hw) (hy _ hw) fun _ => h _
  rw [← c.rank_spike (ι := ι) i v.val]
  rw [J.virtual hl c d hm (hx _ v.property) (hy _ v.property), wt_sq]

theorem permutation (hr : X.Recognized ι E β) (hr' : Y.Recognized ι' E β)
    (h : X.SameTrace ι Y ι') (i : c.I) :
    ∃ j, (c.U i).SameTrace ι (d.U j) ι' := by
  have hb := Bound.recognized hr
  have hb' := Bound.recognized hr'
  have hm := Match.of_integralBound (y := Y.char) (ι' := ι')
    (hr.integralBound c.ok.finitelyRamified) h
  let S := {v | X.BigGood v ∧ Y.BigGood v}
  have hae := c.ok.eventually_bigGood.and d.ok.eventually_bigGood
  obtain ⟨v, hv⟩ := hae.exists
  have hS : S ∈ degreeOne F := hae.degreeOne
  have hx : ∀ w ∈ S, X.BigGood w := fun _ hw => hw.1
  have hy : ∀ w ∈ S, Y.BigGood w := fun _ hw => hw.2
  let u : S := ⟨v, hv⟩
  obtain ⟨j, hj⟩ := exists_same_row
    (c.probe_span hb hS hx) (d.probe_span hb' hS hy)
    (c.probe_dot d G hx hy hm) c.wt_pos d.wt_pos (u, 1) (c.probe_one _) (d.probe_one _)
    (c.cost d G J hS hx hy u hr hb') (d.cost c G J hS hy hx u hr' hb) i
  refine ⟨j, ?_⟩
  filter_upwards [hS] with w hw
  exact c.pair_single d hb (⟨w, hw⟩ : S) (hx _ hw) fun _ => hj _

end Expansion

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
