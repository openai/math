module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.ElevatorGeometry.Geometry
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Launch
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Lifts
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Elevator
public import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.LaunchLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.LaunchWind

/-!
# Elevator from the rotor
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}
variable {I : Type} {Q : Palette S K.G I}

variable [RawAPI] [PeelAPI] [DeficitAPI] [SocketAPI] [ResponseAPI] [CameraAPI] [TensionAPI]

theorem powered [Ambient R] [Finite K.G] [Fintype I]
    {C B τ : ℝ} {t : Rotor.Fork b.r Q.toStock}
    (geo : ElevatorGeometry k) (hb : b.Valid) (sky : SkyBound K C) (good : ∃ p, K.good p)
    (h : Rotor.OK k b Q t C B τ) :
    ∃ (F : Surface K S) (e : Engine F Q), Powered e C B τ := by
  obtain ⟨_,_,he,hk,P,hp⟩ := geo
  obtain ⟨F,D,g⟩ := exists_stage hk hp he hb
  obtain ⟨l,hl,hf,hx⟩ := CameraAPI.install hk hb hp g.slot g.deck g.clings
  have a := g.install l
  let hot : Twist b Q.Hot := t.hot
  let core := joint hot (plain b Q.Rest)
  let full := joint core (plain b Q.Fresh)
  let double := joint core core
  have hotP : Primed k hot := ⟨h.neutral, h.same⟩
  have coreP : Primed k core := hotP.joint_ok (primed_plain _)
  have fullP : Primed k full := coreP.joint_ok (primed_plain _)
  have energ : EnergyBound K := fun x y _ _ => he.add x y
  let z : Launch P (D.install l) Q := {
    stage := a
    core := core
    full := full
    double := double
    coreOK := coreP.ready good
    fullOK := fullP.ready good
    doubleOK := (coreP.joint_ok coreP).ready good
    couple := couple_joint _ _
    repeatKey := couple_joint _ _
    keep := h.keep
    cold := h.cold
    latch := h.latch
    dry := clear_dry (U := core) hb h.neutral (couple_joint hot (plain b Q.Rest))
      (couple_joint core (plain b Q.Fresh))
    tension := TensionAPI.law hk hb hp energ a.slot hl a.deck hx fullP.neutral fullP.same }
  exact ⟨_, z.engine, sky, a.slot, hl, hf, z.law, z.wind sky h.blows⟩

public theorem ascent [PeriodRings] (h : Rotor.Lifts ElevatorGeometry) : Elevator := by
  intro ℓ _ X
  obtain ⟨C,hC,good,hg,kits⟩ := h ℓ X
  refine ⟨C,hC,good,hg,fun k hk => ?_⟩
  obtain ⟨K,S,R,r,s,b,H,M,fg,sky,geo,hb,hh,rep,eqp⟩ := kits k hk
  refine ⟨K,fg,S,H,M,hh,rep,?_⟩
  intro I _ _ w B τ δ _ _ pos hτ fr _
  obtain ⟨t,ok⟩ := eqp I w pos B τ (by linarith [hτ.1, hτ.2]) (by linarith [hτ.1]) fr
  obtain ⟨p,hp⟩ := Filter.nonempty_of_mem hg
  exact powered geo hb sky ⟨p, (rep p hp).1⟩ ok

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
