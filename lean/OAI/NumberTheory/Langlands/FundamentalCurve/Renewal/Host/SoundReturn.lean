module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Soundcheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnDiagram
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# On return, arrange soundcheck

Return fixing a countable set of horizontal families and all their
arrows. We only need a dense set in the chosen level's height.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith
open TopologicalSpace Cardinal

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {c : Bool} [SeparableSpace (m.height s c)]

theorem Host.probes (k : Host l m s) :
    ∃ A : ℕ → Diagram Unit R.B, (∀ n, s.Horizontal (A n)) ∧
      Dense {y : m.height s c | ∃ n, s.vec (A n) 1 = y.val} := by
  let := (k.ball c).coherent
  obtain ⟨T,hT,hc,hd⟩ := (m.D.sub.dense_hvec k.valid c).exists_countable_dense_subset
  obtain ⟨y,rfl⟩ := hc.exists_eq_range hd.nonempty
  choose A ha e using fun n => hT (Set.mem_range_self n)
  refine ⟨_, fun n => (k.ball c).realize.horiz (ha n), hd.mono ?_⟩
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  rw [e]
  exact (m.D.sub.coe_hvec s c (ha n) 1).symm

theorem Host.soundReturn [U.CI] [LimitsAPI] [DiagonalAPI] [RunnerAPI]
    (k : Host l m s) {Λ} (ec : R.EC Λ) (small : #I < Λ.ord.cof) :
    ∃ (p : Passage U (fun _ => R) R) (f : Map R R),
      ScalarRunner p f l m s l m s ∧ Soundcheck p m s c := by
  let := (k.ball c).coherent
  obtain ⟨A,ha,hd⟩ := k.probes (c := c)
  obtain ⟨_,_,_,_,f,_,_,_,⟨d⟩,⟨ret⟩⟩ := ec.smallLimit U small
  have large := ec.large.cof_gt
  have count := aleph0_lt_continuum.trans large
  have iso : ∀ᶠ r in ret.l, ∀ n, ((A n).post (f.seq r.toMap).bundleAF).IsoOn (A n) Set.univ :=
    (eventually_cardinal_forall (mk_le_aleph0.trans_lt count)).mpr fun _ => ret.diagram count _
  obtain ⟨_,runner,e⟩ := ((RunnerAPI.back k.setup k.valid d large ret
    (reg_of_coherent R)).and iso).exists
  refine ⟨_,_,runner,hd.mono ?_⟩
  rintro y ⟨n,hy⟩
  exact ⟨_,⟨runner.diag.some.fieldPass_iso (e n),fun _ => ha n⟩,hy⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
