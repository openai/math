module
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Monopole.OrdinaryEquation
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Monopole.GaugeActions
import OAI.Yamabe.Monopole.SpinFull

namespace OAI

/-! # Naturality of ordinary equations -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [RegularModel X ⊤] [RegularModel Y ⊤]
variable {s : Set X} {f : X → Y} {t : Set Y} {x : X}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace Monopole.Equation

theorem pullW_ordinaryW {P : Bundle Y SO4} {θ : Solder Y E4}
    (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothOn 2 f s) (hm : MapsTo f s t)
    (hi : ∀ x ∈ s, (diffWithin f s x).IsInvertible)
    (hP : P.RegularOn 1 t) (hθ : P.SmoothSolderOn 1 θ t) :
    ((ordinaryW P θ t).pullW f s).AgreesOn
      (ordinaryW (P.pull f) (Solder.pullWithin f s θ) s) s :=
  ⟨fun _ _ => rfl,
   fun x hx => (Solder.leviCivitaWithin_pullWithin SO4.full hx hs ht (hf x hx)
     (eventually_mem_nhdsWithin.mono fun _ h => hm h) (hi x hx)
     (hP _ (hm hx)) (hθ _ (hm hx))).symm,
   fun _ _ => rfl⟩

theorem pull_ordinary {P : Bundle Y SO4} {θ : Solder Y E4}
    (hf : Smooth 2 f) (hi : ∀ x, (diff f x).IsInvertible)
    (hP : P.Regular 1) (hθ : P.SmoothSolder 1 θ) :
    (ordinary P θ).pull f = ordinary (P.pull f) (Solder.pull f θ) :=
  agreesOn_univ.mp <| pullW_ordinaryW uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf.smoothOn (mapsTo_univ _ _)
    (fun _ _ => hi _) hP.regularOn (fun _ _ => hθ _)

variable {P Q : Bundle X SO4} {a : X → SO4} {θ : Solder X E4}

theorem frameW_ordinaryW (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn 1 s) (hQ : Q.RegularOn 1 s)
    (ha : P.SmoothBundleMapOn Q 1 a s) (hθ : P.SmoothSolderOn 1 θ s) :
    ((ordinaryW P θ s).frameW P Q a s).AgreesOn (ordinaryW Q (θ.rotate a) s) s :=
  ⟨fun _ _ => rfl,
   fun x hx => (Solder.leviCivitaWithin_rotate SO4.full hx hs
     (hP x hx) (hQ x hx) (hθ x hx) (ha x hx)).symm,
   fun _ _ => Prescription.rotate_eq_self
     (ρ := SpinGaugeGroup.pos) (σ := SpinGaugeGroup.selfDual) (f := Spinor.moment) SpinGaugeGroup.moment_pos _⟩

theorem frame_ordinary (hP : P.Regular 1) (hQ : Q.Regular 1)
    (ha : P.SmoothBundleMap Q 1 a) (hθ : P.SmoothSolder 1 θ) :
    (ordinary P θ).frame P Q a = ordinary Q (θ.rotate a) :=
  agreesOn_univ.mp <| frameW_ordinaryW uniqueDiffOnLeaves_univ hP.regularOn hQ.regularOn ha.smoothBundleMapOn (fun _ _ => hθ _)

end Monopole.Equation
end Yamabe

end

end OAI
