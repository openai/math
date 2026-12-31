module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Blocks
public import OAI.NumberTheory.Langlands.WeightMonodromy.Result.AwayActual
public import OAI.NumberTheory.Langlands.WeightMonodromy.ZStatement
import OAI.NumberTheory.Langlands.WD.PureBounds
import OAI.NumberTheory.Langlands.WD.Spectra
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.WD.FssOps
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.RootsBase

/-!
# From the single-weight result to AW(i) and Frobenius semisimplicity
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Result

open FRep WeilDegree LocalWeil

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}

theorem block (hx : X.TraceOK) {w : ℕ}
    (s : ∀ v : FinPlace F, v.p.val ≠ p → SingleAwayProperties X v w) :
    AwayBlock X w where
  single := s
  good v hv := by
    simpa only [WeightAt, Int.cast_natCast] using weight_frob hx hv (s v hv.1).pure
  grade v hv g hg j x hr := by
    have t := s v hv
    have pos : 0 < deg g := by rw [hg]; decide
    have d : ((X.wd v).gr j).dim ≠ 0 := by
      rw [← ((X.wd v).gr j).card_roots g]
      exact (Multiset.card_pos_iff_exists_mem.mpr ⟨_,hr⟩).ne'
    have bd : |j| ≤ (w:ℤ) := by
      exact_mod_cast t.pure.grade_bound pos (t.integral_wd g pos) d
    obtain ⟨l,u⟩ := abs_le.mp bd
    exact ⟨by omega,by omega,t.integral_wd g pos _ (Multiset.mem_of_le ((X.wd v).roots_gr_le j g) hr),
      by simpa [hg,q_eq,v.resCard_comp] using t.pure.hasAllNorm hr⟩

omit [PeriodRings] [LocalWDData] [LocalWDTheory] in
private theorem okBlock (hx : X.TraceOK) (w : ℕ) : (X.weightBlock w).TraceOK :=
  hx.of_embeds (X.embeds_sub _)

variable [WeightTheorem] [SingleAwayTheorem]

theorem aw : AwayBlockTheorem := by
  intro F _ _ p _ X ι E C hx ha
  have h := WeightTheorem.weighted hx ha
  exact ⟨h,fun w => block (okBlock hx w)
    (SingleAwayTheorem.away (okBlock hx w) (h.weight w) (h.bound w))⟩

theorem fss {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {C : ℝ}
    (hx : X.TraceOK) (ha : X.ArithmeticBound ι E C) (v : FinPlace F) (hv : v.p.val ≠ p) :
    (X.wd v).Fss := by
  obtain ⟨wt,b⟩ := aw hx ha
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C)
  have ok : ∀ i : Fin N, (X.weightBlock i).TraceOK := fun _ => okBlock hx _
  rw [(Single.wd_iso hv hx (traceOK_pi ok) (wt.decompose N hN)).fss_iff,
    (Single.wd_pi hv ok).fss_iff, WD.fss_pi_iff]
  exact fun i => ((b i).single v hv).fss

theorem frobenius : FrobeniusSemisimplicity := by
  intro F _ _ p _ X hx t ι E C ha v hv
  apply actual_semi hx hv
  exact (WD.fss_tate_iff _ t).mp
    ((Single.wd_tate hv hx t).fss_iff.mp (fss (hx.tate t) ha v hv))

end OAI.NumberTheory.Langlands.WeightMonodromy.Result
