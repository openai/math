module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.IgniteBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Rumble
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Voice
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Towed
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ComesThrough
import OAI.NumberTheory.Langlands.PassCurtain
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.At.Cord
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Lens motion of the calibrated subspace via the restricted spectators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory
open DG PIT
open scoped Ac
variable {I J D : Type} [AddCommGroup D] {p : D → Prop}
    {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {ι : Type} {L : Lab ι}
    {x : Lot K I} {y : Lot K J}

namespace Screen
variable (A : Screen x p L) (k : AF N K) (m : Seal.Mode)

/-- The assumed activation and alignment on one side of the lens. -/
structure Conveys (e : Performance (A.sec m).C N) : Prop where
  mount : x.Mount k
  carnival : A.scene.Carnival m (mount.carriage p) e
  voice : x.hedge.Voice (A.gen m).trace
  staffed : (A.sec m).Staffed

namespace Conveys
variable {A k m} {e : Performance (A.sec m).C N} (h : A.Conveys k m e)
include h

theorem rides : (h.mount.rumble p).Rides (A.key m).trace e.action :=
  h.mount.rides h.voice h.carnival.rides

theorem one (c : x.core.V) (t : D) :
    (A.key m).trace.say (x.core.hor p c c (x.oneArrow h.mount.free c.val) t) =
      aid _ :=
  h.voice (.edge ((x.take p).map (x.core.hor p c c (x.oneArrow h.mount.free c.val) t)))
    (.id _) (.of_forall fun _ => rfl)

end Conveys
end Screen

namespace Projector.Emits
variable [Serre.Available.{0}] [MoritaLaw] [SealLaw]
    {b : x.U.Branch y.U} {P : Projector x y b} {m : Seal.Mode}
    {A : Screen x p L} {B : Screen y p L}
    {r : ℝ} {F : (A.sec m).C ⟶ (B.sec m).C}
    (h : P.Emits m A B r F) (d : A.Dense m) {k : AF N K}
    {e : Performance (A.sec m).C N} {g : Performance (B.sec m).C N}
    (s : A.Conveys k m e) (t : B.Conveys k m g)
include h d s t

theorem convey : e.action.DSlide g.action F := by
  obtain ⟨u,w,i⟩ := d.restrict
  have r₀ := w.cord_acoustic d.ready fun v z =>
    s.carnival.acoustic.narrow ((x.take p).obj v) ((x.take p).obj z)
  exact w.cord_slide r₀ (t.carnival.acoustic.ready.clear m)
    (Lab.Access.shows h.shows)
    s.carnival.toFestive t.carnival.toFestive
    s.rides (h.carries.some.rides s.mount t.mount t.one t.rides)

variable [CurtainLaw N]

theorem draw : (A.sec m).DrawCurtain (B.sec m) e g F :=
  CurtainLaw.draws s.staffed s.carnival.toFestive (h.convey d s t)
    L.base_mem L.base_mem (h.shows L.base_mem)

theorem draw_inv [IsIso F] : (B.sec m).DrawCurtain (A.sec m) g e (inv F) :=
  CurtainLaw.draws t.staffed t.carnival.toFestive (h.convey d s t).inv
    L.base_mem L.base_mem (h.shows L.base_mem).inv

end Projector.Emits
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
