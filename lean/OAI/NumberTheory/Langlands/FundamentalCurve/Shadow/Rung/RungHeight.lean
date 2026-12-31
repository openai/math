module

public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# Horizontal wire heights
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

abbrev s : Scores L.arena (Mor X Y) := L.wires.score

abbrev room (X : B.R.NG) := L.wires.size X

theorem rank (f : Mor X Y) : (s L).rank f = (len _).rk (B.R.ng.map f) := rfl

theorem space (X : B.R.NG) : room L X = (B.R.ofNG X).rank := B.R.rkNG_aid X

theorem charge (f : Mor X Y) :
    (s L).height f = -B.R.deg ((B.R.ofNG X).domain (B.R.ofNG Y) f).obj := rfl

private theorem mass (f : Mor X Y) :
    (s L).height f = B.R.degLength.debit (B.R.ofNG X) (B.R.ofNG Y) f := by
  erw [charge,TorsionLength.debit,degLength_apply]
  have h := B.R.deg_exact ((B.R.ofNG X).domain (B.R.ofNG Y) f).short
  rw [(B.R.neutral_ofNG X).obj.deg] at h
  exact neg_eq_of_add_eq_zero_right h.symm

variable {L}

theorem ambient (hf : (s L).rat f) :
    (B.R.ofNG X).Rat (B.R.ofNG Y) (B.R.ng.map f) := by
  obtain ⟨g,h,rfl⟩ := hf
  exact (L.horiz false).realize.rat_arrow g h


theorem height_nonneg (hf : (s L).rat f) : 0 ≤ (s L).height f := by
  rw [mass]
  exact B.R.degLength.debit_nonneg (ambient hf)

theorem height_neg (hf : (s L).rat f) : (s L).height (-f) = (s L).height f := by
  rw [mass,mass]
  exact B.R.degLength.debit_neg (ambient hf)

theorem height_add {g} (hf : (s L).rat f) (hg : (s L).rat (g : Mor X Y)) :
    (s L).height (f+g) ≤ (s L).height f + (s L).height g := by
  rw [mass,mass,mass]
  exact B.R.degLength.debit_add (ambient hf) (ambient hg)

theorem height_seq {g : Mor Y Z} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).height (f ≫ₐ g) ≤ (s L).height f + (s L).height g := by
  rw [mass,mass,mass]
  exact B.R.degLength.debit_seq (ambient hf) (ambient hg)

theorem height_wr (hf : (s L).rat f) (Z : B.R.NG) :
    (s L).height (f ▷ₐ Z) = (s L).height f * room L Z := by
  rw [mass,mass,space,mul_comm]
  exact B.R.degLength.debit_wr (ambient hf) _


theorem clear_iff (L : T.Level) (f : Mor X Y) :
    (s L).Clear f ↔ (B.R.ofNG X).Integral (B.R.ofNG Y) (B.R.ng.map f) := by
  constructor
  · rintro ⟨rf,h⟩
    have rt := ambient rf
    apply rt.domain_eq_top.mp
    have := rt.torsion_fee
    erw [mass,TorsionLength.debit] at h
    have z := B.R.deg_eq_zero.mp (show B.R.deg _ = 0 from h)
    refine (Sb.ker_proj _).symm.trans ?_
    refine (congrArg Mor.ker (z.eq_to _)).trans ?_
    rw [Mor.ker_zero]
  · intro h
    refine ⟨L.wireRat_of_integral f h,?_⟩
    rw [mass]
    exact B.R.degLength.debit_zero h

theorem clear_lift (L : T.Level) (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (s L).Clear (L.liftArrow f) ↔ (L.wire X).Integral (L.wire Y) f :=
  (clear_iff ..).trans (L.integral_liftArrow_iff _)


omit [SecondCountableTopology T.K] in
private theorem flip {R : Arith} {A C : R.Bundle}
    {e : IsoA A.gen C.gen} (h : A.Rat C e.hom) :
    Nonempty (IsoA (A.domain C e.hom).obj (C.domain A e.inv).obj) := by
  obtain ⟨i,a,b⟩ := h.inv.factors h.roof.inv
  obtain ⟨j,c,d⟩ := h.factors (h.inv.roof.inv (e := e.symm))
  refine ⟨h.domainIso.symm.trans ((IsoA.mk i j ?_ ?_).trans h.inv.domainIso)⟩
  · apply h.src_monic.cancel.mp
    rw [Mor.seq_assoc,c,b,Mor.aid_seq]
  · apply h.inv.src_monic.cancel.mp
    rw [Mor.seq_assoc,a,d,Mor.aid_seq]

theorem height_inv {e : IsoA X Y} (h : (s L).rat e.hom) :
    (s L).height e.inv = (s L).height e.hom := by
  rw [charge,charge,neg_inj]
  exact (B.R.deg_iso (flip (e := B.R.ng.iso e) (ambient h)).some).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
