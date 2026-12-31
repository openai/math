module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.Port.PortSys
import OAI.NumberTheory.Langlands.LMS.Embedding

/-! # Port actions intertwine extensions -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith Place

variable {R S : Arith} {v : R.Place} {w : S.Place} (m : Map R S) (h : m.place v = w)

private theorem via_mk {A B D : R.Bundle} (e : IsoA ((A.tensor D).inB) B.inB)
    (x : v.Lat A) :
    (mk D.inB e).lat x = (x.tensor 0).via B (R.obj.iso e) := by
  rw [lat_mk]
  apply Lat.form_injective
  rw [Lat.form_act, Lat.form_via]
  rfl

theorem lat_map {A B : R.Bundle} (p : BPort A B) (x : v.Lat A) :
    (p.map m.bundleT).lat (A := m.bundle A) (B := m.bundle B) (m.lat h x) = m.lat h (p.lat x) := by
  obtain ⟨D,e,rfl⟩ := p.exists_mk
  rw [map_mk]
  refine Eq.trans ?_ (congrArg (m.lat h) (via_mk (B := B) (D := D) e x).symm)
  erw [m.lat_via, m.lat_tensor, m.lat_zero, Lat.via_via]
  exact via_mk (A := m.bundle A) (B := m.bundle B) (D := m.bundle D)
    ((m.bundleT.mul ..).trans (m.bundleT.iso e)) _

theorem sys_map [LMS.CompletionTheory.{0}] {A B : Row R.B}
    (p : Port A.obj B.obj) (x : v.system A) :
    (p.map m.bundleT).sys (A := m.bundleR.row A) (B := m.bundleR.row B) w (m.loc h x)
      = m.loc h (p.sys v x) := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq ((continuous_sys ..).comp ((m.loc h).continuous A))
      (((m.loc h).continuous B).comp (p.continuous_sys v))
  | ih x =>
    rw [sys_pt, Map.loc_pt, Map.loc_pt, sys_pt]
    exact congrArg (Lat.pt (A := m.bundleR.row B)) (lat_map m h p x)

end OAI.NumberTheory.Langlands.Port
