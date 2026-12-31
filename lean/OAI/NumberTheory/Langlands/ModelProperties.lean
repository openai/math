module

import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityComplete
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Properties of models -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

section
variable {N M : Ac} [Tensor N] [Tensor M]

omit [Tensor M] in
private theorem comm_n (n : ℕ) {X Y : M} (f : Mor X Y) :
    (n • aid X) ≫ₐ f = f ≫ₐ (n • aid Y) := by
  induction n with
  | zero => simp
  | succ n h => rw [succ_nsmul,succ_nsmul,Mor.add_seq,Mor.seq_add,h,Mor.aid_seq,Mor.seq_aid]

theorem TFun.qLinear_target [QLinear N] (m : TFun N M) : QLinear M := by
  constructor
  intro X n hn
  let u := tUnit N
  let F := m.toAF.seq (tRight X)
  have h := F.map_isIso (QLinear.isIso_nsmul_aid u n hn)
  have e : F.map (n • aid u) = n • F.map (aid u) :=
    map_nsmul (F.mapHom u u) _ _
  rw [e,F.map_aid] at h
  let i : IsoA (F u) X := ((tRight X).iso m.unit.symm).trans (tLUnit X)
  exact Mor.IsIso.of_seq_right ((comm_n n i.hom) ▸ (h.seq i.hom_isIso)) i.hom_isIso

end


variable {N M A : Ac.{u}} [Tensor N] [Tensor M] [Tensor A]

theorem WireSquare.scales_iff [Abel N] [Measured N] [Abel M] [Measured M]
    [Abel A] [Measured A] {m : TFun N M} {a : TFun N A} (s : WireSquare m a) (r : ℝ) :
    m.Scales r ↔ a.Scales r :=
  ⟨fun h => (h.seq_one s.scales).of_iso s.iso.toAI,
    fun h => (h.of_iso s.iso.toAI.symm).of_seq_one s.scales⟩

namespace WireSys.Model

variable {S : WireSys N} (m : S.Model)

instance [QLinear N] : QLinear m.cat := m.wire.qLinear_target

instance lengthComplete [S.Complete] : LengthComplete m.cat := by
  apply m.dense.lengthComplete
  intro X
  let e : S.pred X ≃ᵢ Sb (m.wire X) := {
    toFun := m.cut.app
    invFun := m.read.app
    left_inv := m.read_cut
    right_inv := m.cut_read
    isometry_toFun := Isometry.of_dist_eq (fun p q => m.cut.dist_app p q)
  }
  exact e.completeSpace_iff.mp inferInstance

end WireSys.Model

end OAI.NumberTheory.Langlands
