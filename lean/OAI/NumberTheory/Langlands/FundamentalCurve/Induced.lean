module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame

/-! # Choice of induced scores on the cylinder ring -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow

variable {G : Ground} {A : Arena G}

private def dummy {M : Type} : Scores A M where
  rat _ := False
  rank _ := 0
  height _ := 0
  tr _ := id
  depth _ _ := 0
  q _ _ _ := 0
  tan _ := id

namespace Wires.Frame

variable {k : Type} [Field k] {W : Wires A k} {P : Pool W.Live} {d : Model k P}
variable (F : W.Frame d)

open Classical in
def induced : Scores A d.R :=
  if h : ∃ s, F.Good s then h.choose else dummy

theorem good_induced_of_exists (h : ∃ s, F.Good s) : F.Good F.induced := by
  rw [induced, dite_eq_left h]
  exact h.choose_spec

end Wires.Frame
end OAI.NumberTheory.Langlands.FundamentalCurve
