module

public import OAI.NumberTheory.Langlands.GM.Portrait
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

/-!
# Canonical comparison instantiates convention
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open ArithmeticGeometry.Langlands

open scoped FF.Canonical Period.Canonical LocalWD.Canonical
open LocalWD

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (p : ℕ) [Fact p.Prime]

theorem fontaine (h : (resChar K).val = p) :
    ∃ hr : P.Rigid (pClosure K p h), Valid (P.comparison _ hr) := by
  obtain ⟨hr,h⟩ := Canonical.fontaine K p h
  exact ⟨hr,h,Filter.tendsto_id,fun _ => rfl⟩

theorem deligne (h : (resChar K).val ≠ p) :
    ∃ hc : Away.IsParameter (Away.parameter (Canonical.tower K p)),
      Valid (Away.comparison hc (LocalWeil.toGalois K).toMonoidHom) := by
  obtain ⟨hc,⟨t⟩⟩ := (Canonical.deligne K p h).1
  refine ⟨hc, ⟨⟨fun hx => t.frame hx.isContinuous,
    fun hx hy => t.map_eq hx.isContinuous hy.isContinuous⟩⟩, ?_, fun _ => rfl⟩
  simpa using! (LocalWeil.toGalois K).continuous.tendsto 1

open Classical in
/-- Canonical convention. -/
def canonical : Convention K p :=
  if h : (resChar K).val = p then (fontaine K p h).choose_spec.convention
  else (deligne K p h).choose_spec.convention

end OAI.NumberTheory.Langlands.GM
