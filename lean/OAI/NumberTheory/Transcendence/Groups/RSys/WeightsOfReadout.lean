module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
public import OAI.NumberTheory.Transcendence.Groups.RSys.Readable
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-!
# Weights down through readers

A pure subquotient of a system can be read from a pure subquotient of its source.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*} {r : Gen K I → J} {h : HT → I}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m} {U : RSys L J n}

lemma Reads.weightFiltration_eq (hX : Reads r U X) (h : HT → I) :
    U.W (fun t => r (.inl (h t))) = X.W h := by
  unfold W hodgePiece
  rw [funext (fun t => hX.inl (h t))]

lemma Weights.of_reads (hu : U.Weights (fun t => r (.inl (h t)))) (hX : Reads r U X) :
    X.Weights h where
  exhausts := by
    unfold Exhausts
    rw [← funext (fun t => hX.inl (h t))]
    exact hu.exhausts
  isSub_W w := by
    rw [← hX.weightFiltration_eq]
    exact (hu.isSub_W w).of_reads hX

/-- A pure subquotient can be accounted for using a pure source. -/
lemma Subquotient.exists_pure_source {w : ℤ}
    (hs : Y.Subquotient X) (hX : Reads r U X) (hw : Y.PureWeight h w)
    (hu : U.Weights (fun t => r (.inl (h t)))) :
    ∃ (a : FI) (A : RSys L J a) (B : RSys K I a),
      A.Subquotient U ∧ A.PureWeight (fun t => r (.inl (h t))) w ∧
      Reads r A B ∧ Y.Subquotient B := by
  obtain ⟨_,_,_,hi,hi',hr,hv,hvw⟩ := hu.exists_sub w
  obtain ⟨a,A,_,hq,hq',hk,_,ha⟩ := hv.exists_pure_quot hvw
  obtain ⟨_,hZ,hiZ⟩ := hX.mono hi hi'
  obtain ⟨B,hB,hqZ⟩ := hZ.epi hq hq'
  refine ⟨a,A,B,.of_mono_epi hi hi' hq hq',ha,hB,?_⟩
  have he : X.Exhausts h := (hu.of_reads hX).exhausts
  rw [hX.weightFiltration_eq] at hr
  rw [hZ.weightFiltration_eq] at hk
  exact (hs.of_W_le_range he hiZ hr.ge (hw.W_top (he.subquotient hs))).of_ker_le_W
    (hv.of_reads hZ).exhausts hqZ hk.le (hw.W_eq_bot (sub_lt_self w one_pos))

end OAI.NumberTheory.Transcendence.Groups.RSys
