module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SolarMap
public import OAI.NumberTheory.Langlands.Port.PortSys
public import OAI.NumberTheory.Langlands.Port.PortTensor

/-!
# A portal window on generic and local flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

namespace Port

variable {R : Arith} [LengthComplete R.G] {A B : Row R.B}
variable {v : R.Place} (s : Arith.Specialization v)
variable [LMS.CompletionTheory.{0}] [s.Good]

/-- Carry a generic flag through a port. Its solar image is carried via
the corresponding local portal. -/
theorem vent (p : Port A.obj B.obj) (x : R.generic A) :
    ∃ y : R.generic B, (∀ t, (B.toScore y).ge t = p.cut (A := A.bdl) (B := B.bdl) ((A.toScore x).ge t)) ∧
      s.app y = p.sys v (s.app x) := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  refine ⟨R.generic.act e (R.generic.mul x 0), fun t => ?_, ?_⟩
  · erw [Row.toScore_act,Row.toScore_mul,Row.toScore_zero,Score2.toScore_tensor, Score.tensor, Score2.toScore_zero,
      IndepPair.tensor_zero,cut_mk D.bdl,Sb.tensor_top]
    rfl
  · rw [sys_mk,s.app_act,s.app_mul,s.app_zero]

variable {T : Arith} [LengthComplete T.G] [Arith.IsDense T]
variable (m : T.Map R) {w : T.Place} (h : m.place w = v)
variable (r : Arith.Specialization w) [r.Good] {C : Row T.B}

theorem vent_ext (p : Port (m.bundleR.row C).obj B.obj) (x : T.generic C) :
    ∃ y : R.generic B,
      (∀ t, (B.toScore y).ge t =
        p.cut (A := m.bundle C.bdl) (B := B.bdl) (m.g.sub ((C.toScore x).ge t))) ∧
      s.app y = p.sys (A := m.bundleR.row C) v (m.loc h (r.app x)) := by
  obtain ⟨y,u,f⟩ := vent s (A := m.bundleR.row C) p (m.generic x)
  refine ⟨y,fun t => ?_,?_⟩
  · rw [u,m.generic_toScore]; rfl
  · rw [f]
    exact congrArg (p.sys (A := m.bundleR.row C) v) (m.loc_solar h r s x).symm

end Port

end OAI.NumberTheory.Langlands
