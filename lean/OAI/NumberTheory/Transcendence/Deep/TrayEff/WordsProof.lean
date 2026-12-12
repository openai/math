module

public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Words
import OAI.NumberTheory.Transcendence.Deep.Explicit.Recognition

/-!
# Differential words, via PD differential forms
-/

namespace OAI.NumberTheory.Transcendence.Effective

open Tray

public theorem UWords.assemblyStep : UWords where
  words R _ P L f hp i x hx := by
    intro T
    have b := (basic_at R).pureZero
    let φ := U.fromForms b L f
    obtain ⟨y,hy,rfl⟩ := (U.recognition b L f).lifts hx
    let D := (U.arrow L f).D
    obtain ⟨l,hl,rfl⟩ := DWords.forms_words D (U.units_log L f hp) hy
    refine ⟨l,hl,?_⟩
    have c (a : T.deg0) : φ.f (D.of a) = a :=
      congrArg GA.Piece.val (U.fromForms_coeff_ring b L f a)
    have d (a : T.deg0) : φ.f (D.Dx a) = T.d a := by
      rw [← Diff.d_of]
      exact (φ.map_d _).trans (congrArg T.d (c a))
    change _ = φ.f _
    rw [DWords.map_eval]
    simp only [d,c]
    rfl

end OAI.NumberTheory.Transcendence.Effective
