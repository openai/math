module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Motion

/-!
# Building a motion

Give twists with a possibly incomplete system of semilinear maps,
as long as the degree zero component includes the wires and lies
among morphisms. This upgrades to a motion respecting *all*
morphisms: twists preserve morphisms via graph cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

structure MotionSeed (H : Stage) where
  Seed : ℝ → (X Y : H.Obj) → (X → Y) → Prop
  zero {X Y f} : Seed 0 X Y f → IsHom X Y f
  wire {X Y : H.Obj} {f} : f ∈ H.wire X.mark Y.mark → Seed 0 X Y f
  comp {s t X Y Z f g} : Seed s X Y f → Seed t Y Z g →
    Seed (s+t) X Z (fun x => g (f x))
  tw (s : ℝ) (X : H.Obj) : H.Mark X
  push (s) (X) : Seed s X ⟨_, tw s X⟩ (fun x => x)
  pull (s) (X) : Seed (-s) ⟨_, tw s X⟩ X (fun x => x)
  adm (s) (X) (U) : H.adm (tw s X) U ↔ H.adm X.mark U
  vol (s) (X) : H.wt (tw s X) ⊤ = X.vol

namespace MotionSeed
variable {H : Stage} (P : H.MotionSeed)
variable {s t : ℝ} {X Y Z : H.Obj}

@[implicit_reducible] def twist (s : ℝ) (X : H.Obj) : H.Obj := ⟨_, P.tw s X⟩

theorem hom_of {f} (h : P.Seed s X Y f) : IsHom (P.twist s X) Y f :=
  P.zero (by simpa using! P.comp (P.pull s X) h)

theorem twist_wire (s) {f} (h : f ∈ H.wire X.mark Y.mark) :
    IsHom (P.twist s X) (P.twist s Y) f :=
  P.hom_of (by simpa using! P.comp (P.wire (X := X) (Y := Y) h) (P.push s Y))

theorem twist_hom (s) {f} (h : IsHom X Y f) :
    IsHom (P.twist s X) (P.twist s Y) f := by
  have hp : IsHom (P.twist s (X ×ₒ Y)) (P.twist s X) Prod.fst :=
    without_expected_type P.twist_wire (X := X ×ₒ Y) (Y := X) s (H.wfst ..)
  have hq : IsHom (P.twist s (X ×ₒ Y)) (P.twist s Y) Prod.snd :=
    without_expected_type P.twist_wire (X := X ×ₒ Y) (Y := Y) s (H.wsnd ..)
  have back : IsHom (P.twist s X ×ₒ P.twist s Y) (P.twist s (X ×ₒ Y)) (fun z => z) :=
    IsHom.of_comp_injective ⟨_, hp.prod hq⟩ (fun _ _ e => e) (IsHom.id _)
  have hg : (P.twist s (X ×ₒ Y)).IsCut (fun p => f p.1 = p.2) := by
    obtain ⟨U,hU⟩ := h
    exact ⟨⟨_, (P.adm ..).mpr U.adm⟩, hU⟩
  exact without_expected_type hg.comp back

def motion (u : ℝ) (hu : 0 < u) : H.Motion where
  unit := u
  pos := hu
  Semi s X Y := IsHom (P.twist s X) Y
  zero {X Y f} := by
    have go : IsHom X (P.twist 0 X) (fun x => x) := P.zero (P.push 0 X)
    have back : IsHom (P.twist 0 X) X (fun x => x) := P.zero (by simpa using! P.pull 0 X)
    exact ⟨fun h => without_expected_type h.comp go, fun h => without_expected_type h.comp back⟩
  comp {s t X Y Z f g} hf hg := by
    have k : IsHom (P.twist (s+t) X) (P.twist t (P.twist s X)) (fun x => x) :=
      P.hom_of (P.comp (P.push s X) (P.push t (P.twist s X)))
    exact without_expected_type hg.comp ((P.twist_hom t hf).comp k)
  tw := P.tw
  push s X := P.hom_of (P.push s X)
  pull s X := P.hom_of (P.pull s X)
  tw_adm := P.adm
  tw_wt := P.vol

theorem semi (u hu) {f} (h : P.Seed s X Y f) :
    (P.motion u hu).Semi s X Y f := P.hom_of h

end MotionSeed
end OAI.NumberTheory.ShaFiniteness.Stage
