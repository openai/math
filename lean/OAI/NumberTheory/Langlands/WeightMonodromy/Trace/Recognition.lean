module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.RankRead
public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.SparseInduction
import OAI.NumberTheory.Langlands.FRep.PiCopies
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction

/-!
# Recognition by powered rows and ranks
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

theorem exists_expansion (hx : X.TraceOK) : Nonempty (Expansion X) := by
  obtain ⟨I, hI, U, m, hs, hp, hm, e⟩ := hx.semisimple.exists_iso_pi_copies
  exact ⟨⟨I, U, m, hm, e, hs, hp, FRep.embeds_of_pi_copies hm e, hx⟩⟩

theorem bound [PoweredTrace] [IndFrobAPI] (hx : X.TraceOK)
    (ha : X.SparseArithmeticBound ι E β) : Bound X β := by
  let f := ClosureHom.of (algebraMap ℚ F)
  intro v hv
  have hu := hv.unramified_galInd f
  exact FRep.rootBound_of_galInd hu
    (PoweredTrace.bound (hx.galInd f) (ha.galInd hx.finitelyRamified f) _ hu) rfl

namespace RankJ

variable (J : RankJ)
include J

theorem sparse [PoweredTrace] [IndFrobAPI] (hx : X.TraceOK)
    (ha : X.SparseArithmeticBound ι E β) : X.Recognized ι E β := by
  have hb := bound hx ha
  refine ⟨ha.finite, ha.nonneg, ?_, fun v hv t ht => (hb v hv t ht).1,
    fun v hv t ht => (hb v hv t ht).2⟩
  obtain ⟨c⟩ := exists_expansion hx
  obtain ⟨S, u, hs, -, -, _, -, _, -, he⟩ := ha.bound
  have hl : SampleFilter (cofinite ⊓ 𝓟 S) := ⟨S, u, hs, rfl⟩
  intro v hv j hj
  refine J.jordan hl c c hb (Match.of_roots ha.finite ha.nonneg ?_ ?_) hv hv
  · filter_upwards [hx.eventually_bigGood.filter_mono hl.le_cofinite] with w hw
    exact hb w hw
  · apply Eventually.filter_mono inf_le_right
    rw [eventually_principal]
    intro w hw
    obtain ⟨-, t, ht, he', -⟩ := he w hw
    exact ⟨_, ht, he', he'.trans (hj t ht).symm⟩

theorem compare (hx : X.TraceOK) (hy : Y.TraceOK)
    (hr : X.Recognized ι E β) (h : X.SparseSameTrace ι Y ι') :
    X.RecognizedPair ι Y ι' := by
  obtain ⟨c⟩ := exists_expansion hx
  obtain ⟨d⟩ := exists_expansion hy
  obtain ⟨S, u, hs, he⟩ := h
  have hl : SampleFilter (cofinite ⊓ 𝓟 S) := ⟨S, u, hs, rfl⟩
  have hb := Bound.recognized hr
  apply J.compare_match hl c d hb
  apply Match.of_roots hr.finite hr.nonneg
  · filter_upwards [hx.eventually_bigGood.filter_mono hl.le_cofinite] with v hv
    exact hb v hv
  · have hs' : ∀ᶠ v in cofinite ⊓ 𝓟 S, v ∈ S := mem_inf_of_right (mem_principal_self S)
    filter_upwards [hx.eventually_bigGood.filter_mono hl.le_cofinite, hs'] with v hv hv'
    obtain ⟨t, ht, e⟩ := FRep.descent_aFrobTrace_of_roots (hr.roots hv)
    obtain ⟨s, e', h⟩ := he v hv'
    obtain rfl := ι.injective (e.symm.trans e')
    exact ⟨_, ht, e, h⟩

theorem recognition [PoweredTrace] [IndFrobAPI] : RecognitionTheorem where
  sparse := J.sparse
  compare := J.compare
  arithmetic hx ha := J.sparse hx ha.sparse
  pair hx hy hr h := J.compare hx hy hr h.sparse
  transfer hx hy hr h :=
    J.sparse hy ((hr.arithmeticBound hx.finitelyRamified).transfer h).sparse
  galRes hx hr _ _ _ f := J.sparse (hx.galRes f)
    ((hr.arithmeticBound hx.finitelyRamified).galRes f hx.finitelyRamified).sparse

end RankJ

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
