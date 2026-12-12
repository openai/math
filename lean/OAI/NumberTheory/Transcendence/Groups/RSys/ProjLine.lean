module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-! # Projections for line twists -/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.GeneratedBy

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {t : RSys K I Unit} {Y : RSys K I m}

lemma lineTwist (hx : X.GeneratedBy Y) (ht : t.GeneratedBy Y) :
    (X.lineTwist t).GeneratedBy Y :=
  (tensorClosed_principal Y).lineTwist hx ht

lemma proj_lineTwist (hx : X.GeneratedBy Y) (ht : t.GeneratedBy Y) (g : Y.group) :
    ((hx.lineTwist ht).proj g).val = gl1 (ht.proj g).val • (hx.proj g).val := by
  rw [gl1_smul_eq_reindex]
  generalize (hx.lineTwist ht) = h
  revert h
  rw [lineTwist_eq_tens]
  intro h
  rw [(hx.tens ht).proj_reindex, hx.proj_tens ht]

end OAI.NumberTheory.Transcendence.Groups.RSys.GeneratedBy
