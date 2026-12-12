module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Geometric
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Ready
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import OAI.NumberTheory.Transcendence.MumfordTate.D.HeightPeriod
import OAI.NumberTheory.Transcendence.MumfordTate.D.Irrationality
import OAI.NumberTheory.Transcendence.MumfordTate.D.Distance
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Fields

/-!
# P1 D.5 assembly

* Use G-height for a ready comparison system.
* Transfer to general periods; result independent of `pp`.
* Transfer to KZ periods using only forward inclusion. See also `KZ.Fields`.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups Deep Arith

theorem FrameRule.periodField_eq {K : IntermediateField ℚ ℂ} {I J : Type}
    (R : FrameRule K I) (S : FrameRule K J) :
    R.Geometric.periodField = S.Geometric.periodField := by
  have aux {M N : Type} (P : FrameRule K M) (Q : FrameRule K N) :
      P.Geometric.periodField ≤ Q.Geometric.periodField := by
    rw [FrameRule.Geometric, RSys.Pred.periodField_generate, RSys.Pred.periodField_le_iff]
    rintro n _ _ _ ⟨X, i, r, rfl⟩
    have h := RSys.Pred.matrixField_le_periodField
      (p := Q.Geometric) (X := Q.obj r) (Q.geometric_rat r)
    rw [FrameRule.obj_P] at h ⊢
    exact h
  exact le_antisymm (aux R S) (aux S R)

theorem geometricPeriodField_eq (pp pp' : PP) :
    (Geometric pp).periodField = (Geometric pp').periodField := by
  rw [(geoClosed_geometric pp).periodField_eq_adjoin_bot,
      (geoClosed_geometric pp').periodField_eq_adjoin_bot]
  have he : (Geometric pp ⊥).periodField = (Geometric pp' ⊥).periodField :=
    FrameRule.periodField_eq _ _
  rw [he]

namespace D

theorem GeoHeight.assemblyStep (hh : G.EstablishedHeight)
    (hr : G.ReadyExists) [FiniteTransfer] : GeoHeight := by
  obtain ⟨pp', _⟩ := hr
  intro pp
  rw [geometricPeriodField_eq pp pp']
  exact HeightAll.periodField (geo := Geometric pp') (hh _ _ pp'.established) (geoClosed_geometric pp')

theorem KZHeight.assemblyStep (hr : G.ReadyExists)
    (hg : GeoHeight) [KZ.CellCapture] : KZHeight := by
  obtain ⟨pp, -⟩ := hr
  exact (hg pp).mono (KZ.periodField_le pp)

theorem GeoIrrationality.assemblyStep (hg : GeoHeight) :
    GeoIrrationality := fun pp => (hg pp).irrationality

theorem GeoDistance.assemblyStep (hg : GeoHeight) [Geo.SA.QE] :
    GeoDistance := fun pp => (hg pp).distance

end D
end OAI.NumberTheory.Transcendence.MumfordTate
