module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Refrain
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.SleeveRule
import OAI.NumberTheory.Langlands.LatticeModifications.BP.Measure
import OAI.NumberTheory.Langlands.LatticeModifications.BP.Transit
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Reading a credited charge as its own refrain

Admission by entering a paid venue; recurrence by replaying the credit.
No separate comparison of calibrated norms upon entry.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open DG Lab

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {ι κ I : Type} {L : Lab ι} {M : Lab κ} {A : Scene L} {X : Gadget A M}
    {p : Route ι κ} {c : Seal.Mode} {s : Spec κ} {k : ℝ}
    {χ : (A.sec c).C.Obj → ℂ}
    {U : UFrame I} {f : (A.sec c).ReplayArrow U}

theorem Score.versicle [BookLaw] [SealLaw] [Price.InitialAPI] [CurtainLaw N]
    (h : Score c p X s k χ) (v : Valid c p X) (e : s.exact)
    {a : Performance (A.sec c).C N} {r : A.seed.Carriage N}
    {b : Performance X.V.C N}
    (carnival : A.Carnival c r a)
    (fest : X.V.Festive b)
    (rides : r.Rides X.g.trace b.action)
    (ci : U.CI)
    (trip : Trip c p X U (fun _ => X) f 1) :
    χ ∈ (A.sec c).refrain a f := by
  have vl := v.license
  have vs := v.staffed
  have := vs.finite
  obtain ⟨q, qc, fund, pay, spec⟩ := id h
  have paid := fund.through qc
  constructor
  · refine CurtainLaw.ticket carnival vl fest rides pay paid ?_
    rw [show q = _ from funext (spec.prescribed e)]
    exact CurtainLaw.writer vl.toStaffed fest s.writer

  · -- Sampled pullback as in `Sleeve`.
    have ret : Venue.Sleeve U (fun _ => A.sec c) f χ (fun _ => χ) := by
      constructor
      · obtain ⟨cχ, M', b'⟩ :=
          pay.through_at vs vl (L.tube_subset_ctube L.base_mem) paid
        exact ⟨⟨ci, vs.finite, _, .of_forall fun _ => vs.bench⟩,
          .of_forall fun _ => cχ, _, .of_forall fun _ => b'⟩
      · have back := trip.pull (z := fun _ => χ) (.of_forall fun _ => h)
        rw [DMap.collect_one] at back
        exact h.compare_exact v e back e (fun _ => rfl)
    exact fun _ _ i => ret.tendsto i.some

end OAI.NumberTheory.Langlands.LatticeModifications.BP
