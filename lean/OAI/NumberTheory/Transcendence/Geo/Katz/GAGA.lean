module

public import OAI.NumberTheory.Transcendence.Geo.Katz.Center
public import OAI.NumberTheory.Transcendence.Geo.Katz.DiffTerms
public import OAI.NumberTheory.Transcendence.Geo.QC.GAGA
public import OAI.NumberTheory.Transcendence.Geo.Along.HBC
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# GAGA application in disk comparison
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Katz.Disk

open LogFam

attribute [local instance] algScalar

variable (D : Disk) (j : D.J)

lemma projective_f : IsProjective (D.f j) := by
  have : IsProjective (D.f j ≫ inv D.s) := by
    rw [f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact D.proj j
  exact IsProjective.of_comp _ (inv D.s)

lemma comparison [QC.GAGA] :
    QC.FlatComparison.{0,0} D.σ (D.unit.toMap.app j).ring (D.αj j) (D.scalar j)
      ModSh.FP := by
  have := D.projective_f j
  rw [D.αj_eq]
  exact QC.GAGA.disk D.disk' D.ball (D.f_base j) (D.L.obj j).rho
    (D.isOpenEmbedding_incl j).isEmbedding (D.range_incl j)
    (fun _ => Function.bijective_id)

attribute [local irreducible] DR hcoeff Disk.compare
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg

lemma bc_of_hbc
    (h :
      letI := (constMap D.F D.α).scalar
      letI := D.c.scalar
      D.arrow.cx.rg.HBC D.σ)
    (W : Cell D.J) (i : ℤ) :
    D.BC W i := by
  let := (constMap D.F D.α).scalar
  let := D.c.scalar
  have h' : IsBC D.σ (D.arrow.cx.hcell W i) :=
    (Cx.NatX.HBC.cohNat W h D.disk.flat).isBC i
  exact ⟨(h'.comp (IsBC.of_linearEquiv (hcoeff D.F D.α W i))).congr (by simp)
    (fun x => (D.compare_apply W i x).symm)⟩

structure Compliant : Prop where
  bounded (j : D.J) : (D.F.obj j).diff.cdga.cx.Bounded
  finite (j : D.J) (i : ℤ) : ((D.F.obj j).diff.piece i).FP

theorem baseChange [QC.GAGA] (h : D.Compliant)
    (W : Cell D.J) (i : ℤ) : D.BC W i := by
  apply D.bc_of_hbc
  exact fun v => (D.allows v.unop).hbc
    ((diffs_over D.F D.α).obj _) (D.over.obj _) (D.comparison _)
    (D.bc _) (h.bounded _) (h.finite _)

theorem theorem_of_compliant [Betti.AnRegular] [QC.GAGA]
    (h : ∀ D : Disk, D.Compliant) :
    DiskTheorem :=
  theorem_of_bc (fun D => D.baseChange (h D))

end OAI.NumberTheory.Transcendence.Katz.Disk
