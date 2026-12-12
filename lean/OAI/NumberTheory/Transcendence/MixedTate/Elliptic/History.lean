module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HistorySpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classes
import OAI.NumberTheory.Transcendence.Fields.Core

/-! # Elliptic periods in the P2 introduction -/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

theorem TripleHistory.assemblyStep
    (h : PeriodTheorem) [EllipticClassification] (c : ClassBacking.{0}) :
    TripleHistory := by
  have triple {ι : Type} [Finite ι] {A} (ha : Independent (ι := ι) A) (τ : ι → UpperHalfPlane)
      (he : ∀ i, j (τ i) = jInvariant (A i)) :
      AlgebraicIndependent FT (triples τ) :=
    (IndependenceOver.triple h ha τ he).mono_base le_sup_left
  refine ⟨triple, ?_⟩
  intro τ hn hj
  obtain ⟨A,ha,e⟩ := EllipticClassification.exists_curve hj
  have : Independent (fun _ : Unit => A) :=
    ⟨fun _ => ha, fun _ => not_not.mp <| mt
      (c.cm ha τ ((EllipticClassification.agrees ha τ).mp e.symm)).mp hn, by
        intro i j h; exact (h (Subsingleton.elim i j)).elim⟩
  have ai := triple this (fun _ => τ) (fun _ => e.symm)
  have ak : AlgebraicIndependent qbar _ := ai.restrictScalars (algebraMap qbar FT).injective
  have eq : Set.range (triples (fun _ : Unit => τ)) = {(τ : ℂ), j' τ, j'' τ} := by
    ext
    simp [triples, Set.mem_range, Fin.exists_fin_succ, eq_comm]
  dsimp
  rw [← eq, IntermediateField.trdeg_adjoin_of_ai ai, IntermediateField.trdeg_adjoin_of_ai ak]
  simp

theorem QuasiTheorem.assemblyStep
    (h : PeriodTheorem) [TripleTheory] [QuasiTheory] : QuasiTheorem where
  mt ha hn X hx := (TripleTheory.mt ha hn X hx).1
  transcendence ha hn _ _ _ p q := by
    obtain ⟨f,X,_,_,hm,e⟩ := QuasiTheory.comparison ha p q
    rw [← e]
    have ai := IndependenceOver.four h ha hn X ⟨f,hm⟩
    refine ⟨ai, (IntermediateField.trdeg_adjoin_of_ai ai).trans ?_⟩
    norm_num

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
