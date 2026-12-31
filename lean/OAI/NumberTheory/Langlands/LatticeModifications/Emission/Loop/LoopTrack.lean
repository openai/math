module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Festival

/-!
The loop on full-face appointments, unrestricted bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission _root_.CategoryTheory Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
variable {I : Type} {U : UFrame I}
variable {D : Depot K}
variable {y : Year K S} {p : y.Buttons} {s : ℕ → ℕ} {A : S.Request} {c F : Face}
variable {i j : (S.theme I).Pad U}

namespace Emission.Loop

abbrev buttons {y : Year K S} (p : y.Buttons) (I : Type) :
    (years y I).Buttons := fun _ => p

abbrev Ground (U : UFrame I) (y : Year K S) (p : y.Buttons) (s : ℕ → ℕ)
    (A : S.Request) (c F : Face) :=
  (years y I).Ground (U := U) ⊤ (buttons p I) s (patch A I) c F

structure Ringing (U : UFrame I) (y : Year K S) (p : y.Buttons) (s : ℕ → ℕ)
    (A : S.Request) (c F : Face) : Prop where
  ci : U.CI
  once : Ground U y p s A c F
  twice : Ground (two U) y p s A c F

abbrev Fits (A : S.Request) (c F : Face) (i : (S.theme I).Pad U) :=
  (patch A I).Fits ⊤ c F i

omit [Serre.Available] in
lemma Fits.valid (hi : Fits A c F i) : i.tempo.Valid := hi.in_time

omit [Serre.Available] in
lemma cross (hi : Fits A c F i) (hj : Fits A c F j) :
    (left i).tempo ≤ (right j).tempo := Tempo.left_le_right hi.valid hj.valid

namespace Ringing

variable (h : Ringing U y p s A c F)
include h

omit [Serre.Available] in
lemma reunion (r : (two U).Reindex U) :
    (years y I).Reunion r ⊤ ⊤ (buttons p I) s (patch A I) (patch A _) c F where
  left := h.once
  right := h.twice
  opens _ := id

omit [Serre.Available] in
lemma slow_fits (hi : Fits A c F i) : Fits A c F (left i) :=
  (h.reunion (slow U)).piece hi (hi.valid.sync_left _) (hi.valid.play _)

omit [Serre.Available] in
lemma fast_fits (hi : Fits A c F i) : Fits A c F (right i) :=
  (h.reunion (fast U)).piece hi (hi.valid.sync_play _) (hi.valid.play _)

omit [Serre.Available] in
lemma again (hi : Fits A c F i) :
    (years y I).Again (slow U) (buttons p I) s c i.data :=
  ⟨h.once.grown hi, h.twice.grown (h.slow_fits hi)⟩

omit [Serre.Available] in
lemma festival :
    (years y _).Festival (.id (two U)) ⊤ (fun _ => ⊤) (buttons p _) s (patch A _) c F where
  ci := h.ci
  bij := Function.bijective_id
  full := h.twice
  rows := .of_forall fun _ => h.once

end Ringing

omit [Serre.Available] in
lemma waves (hi : Fits A c F i) :
    Waves (.id (two U)) (fun _ => ⊤) (right i).tempo (fun _ => i.tempo) :=
  .of_forall fun _ => ⟨hi.valid.sample U _, hi.valid⟩

end Emission.Loop

end OAI.NumberTheory.Langlands.LatticeModifications
