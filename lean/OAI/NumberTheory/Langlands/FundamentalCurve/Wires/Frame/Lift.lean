module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame

/-!
# Lift wordwise measurements to the pool

Pick arbitrary word presentation (or a dummy if none). Evaluate by
the same choice for all `ψ`. To prove a predicate on that result
for any presentation see `LiftBasic`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P} (F : W.Frame d)

open Classical in
private def choice (x : d.R) : Σ w : P.Word, Mor w.obj w.obj :=
  if h : ∃ p : Σ w : P.Word, Mor w.obj w.obj, F.put p.1 p.2 = x
  then h.choose else ⟨(P.exists_word ∅).choose,0⟩

def lift {α : Sort*} (ψ : (w : P.Word) → Mor w.obj w.obj → α)
    (x : d.R) : α :=
  ψ (F.choice x).1 (F.choice x).2

theorem lift_exists {x : d.R} (h : ∃ w f, F.put w f = x) :
    ∃ w f, F.put w f = x ∧ ∀ {α : Sort*} (ψ : (u : P.Word) → Mor u.obj u.obj → α),
      F.lift ψ x = ψ w f := by
  refine ⟨_,_,?_,fun _ => rfl⟩
  have hh : ∃ p : Σ w : P.Word, Mor w.obj w.obj, F.put p.1 p.2 = x := by
    obtain ⟨w,f,h⟩ := h
    exact ⟨⟨w,f⟩,h⟩
  rw [choice,dite_eq_left hh]
  exact hh.choose_spec

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
