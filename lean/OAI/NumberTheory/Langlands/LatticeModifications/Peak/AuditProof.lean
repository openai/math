module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court.Troupe.AuditPool
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Branch.AuditFitting

/-! Audit criterion proof. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Lab _root_.CategoryTheory Court

variable [BUP.Law] [Price.InitialAPI] [BookLaw]

public theorem audit_tied {ι σ : Type} {S : Test ι} {L : Lab σ}
    {b : Branch S L} {D z k}
    (a : b.Audit D) (c : b.Cap z k) : b.Tied z k where
  good M n f := (branch_cape a c M n f).good_defer
  display M N m n F r s f g := by
    obtain ⟨u,leg,pay,i⟩ := a.display M N m n F r s f g
    obtain ⟨_,o,e⟩ := same_cross (branch_cape a c M m f) (branch_cape a c N n g)
      leg ((u.collect_eq_iff_forall _ _ leg.pos.ne').mpr pay)
    exact ⟨_,o,fun X => obj_square e (i X)⟩
  joint {I U} _ M m K h := by
    intro N f g X
    obtain ⟨_,leg,pay,r⟩ := a.gather M m K h f g
    obtain ⟨t,i,j⟩ := r X
    have v := Troupe.mk (U := U)
      ⟨inferInstance,a.source,D,.of_forall fun i => a.bench _ (m i) (f i)⟩
      (fun i => branch_cape a c _ (m i) (f i))
    have w := branch_cape a c N h.complete g
    exact v.joint w leg (v.collects w pay) t i j

public theorem audit_assembly : AuditLaw where
  tied := audit_tied
  plumb {ι σ S L b D H} a h := by
    have tied (z) (hz : 0 < (z : ℂ).im) : ∃ k, b.Tied (z • rc (qr H)) k := by
      obtain ⟨_,c⟩ := a.anyCap (Branch.primary_spot h hz)
      exact ⟨_,audit_tied a c⟩
    refine {
      heading := h
      feasible := a.feasible
      complete := ?_
      access := a.access h
      primary_fits := ?_
      tied := tied _ (by simp)
    }
    · intro M m f z hz
      obtain ⟨_,t⟩ := tied z hz
      exact (t.good M m f).complete
    · intro z hz
      obtain ⟨_,t⟩ := tied z hz
      exact t.fitting

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
