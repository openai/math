module

public import OAI.NumberTheory.Langlands.Low.Door.DoorCivil
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Dock
public import OAI.NumberTheory.Langlands.Low.Brew
import OAI.NumberTheory.Langlands.Low.Door.Ready
import OAI.NumberTheory.Langlands.LowScale
import OAI.NumberTheory.Langlands.Low.Loom

/-!
# Fully open doors

With a candle we have the stronger PP-level generation comparison at
all widths. For varying widths we always choose depth 1 but change units
before brewing. This supplies completeness for the gears.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open scoped Ac

open LatticeModifications Lander

set_option autoImplicit false

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  (L : Door A.center F)
  (e : {x : ℝ // 0 < x})

theorem locker_dock (K : Candle A.center F) :
    (L.locker e).DockLink (A.armor.socket e) := by
  exact ⟨(A.narrow e).comp (K.link e.property).e, fun p hp => by
    obtain ⟨q,hq⟩ := ((K.link e.property).free_iff ((A.widen e).sb p)).mp
      ((A.widen_supports e _ p).mpr hp)
    exact ⟨q, (congrArg (A.narrow e).sb hq).trans ((A.widen e).symm_sb _ _)⟩⟩

variable [Serre.Available.{0}] [Brew] [ChurchAPI] [StarTensor C] [WindowTensor C]

theorem locker_saturated (K : Candle A.center F) {I : Type}
    (U : UFrame I) (w : I → {x : ℝ // 0 < x}) :
    Saturated U (fun i => (L.locker (w i)).gear) := by
  let R (i : I) : System (A.center.scale _ (w i).property) (.scaled _ (w i).property) :=
    { C := C, F := F, light := K.scale _ _ }
  suffices (fun i => (L.locker (w i)).gear) = (fun i => (R i).eye one_pos) by
    rw [this]
    exact ⟨_, (church U R).loom_full _, (church U R).loom_faithful _⟩
  funext i
  change gear F _ = gear F (mul_pos (w i).property one_pos)
  congr 1
  simp

theorem window_general (s : Spigot.Supply A.center.W.rank)
    (all : ∀ {d} (hd : 0 < d) {X} (u : Sb (win d (F X))), L.On hd u)
    (K : Candle A.center F) : L.window.General where
  ready e := {
    on := L.gear_on (maximal_center A) s (Cloud.normalize e).property
      (L.locker_floats (Cloud.normalize e)) (all _)
    rank := (L.window_civil s).rank e
    stock := (L.window_civil s).stock e
  }
  width := (L.window_civil s).width
  dock _ := L.locker_dock _ K
  loom U e := L.locker_saturated K U (Cloud.normalize ∘ e)

end OAI.NumberTheory.Langlands.Low.Door
