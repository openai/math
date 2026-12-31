module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI

/-! # Continuity of the creator salary -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Lab WTProgram _root_.CategoryTheory

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [WTProgram R] [MarkProper R.p R.k R.n R.E] [WTInjectAPI R]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {μ : (A.alcove d).Stamp}
    (a : A.WTReady) (v : d.Valid) (t : (A.alcove d).Trusted μ)
    (i : R.I) (j : ℕ)
include a v t

theorem continuous_inject (e) {k}
    (x : Op (bounded R.p R.k R.σ (S.profile i).word k).toPt) :
    Continuous (run A d i j e μ ∘ₗ MarkCH.inject A.D.wtRep x) := by
  obtain ⟨T,y,m,hy,h⟩ := t.affords
  have : ∃ r, 0 < r ∧ ∀ z, r ≤ y z := by
    cases isEmpty_or_nonempty σ
    · exact ⟨1,one_pos,isEmptyElim⟩
    · obtain ⟨k,b⟩ := Finite.exists_min y
      exact ⟨_,orthant_pos.mp hy k,b⟩
  obtain ⟨_,p,b⟩ := this
  obtain ⟨_,_,h'⟩ := (WTInjectAPI.injectBound A a d v i j e).bound x T
  exact ((run A d i j e μ ∘ₗ MarkCH.inject A.D.wtRep x).mkContinuous
    _ (h' t h p b)).continuous


variable [ProperCancel (Space R.k)] [ChowPointAPI R.k]

theorem continuous_on_of (e) {T : Space R.k} (ht : BProper T.toPt)
    (f : T ⟶ marked R.p R.k R.σ (S.profile i).word) (x : CH T) :
    Continuous (fun w => run A d i j e μ (MarkCH.of A.D.wtRep ht f x w)) := by
  obtain ⟨k,hk⟩ := MarkProper.mapsBounded ht f
  rw [MarkCH.of_eq_inject _ ht hk]
  exact continuous_inject a v t i j e _

variable [MarkActionLaws R.p R.k R.n R.E]

set_option backward.isDefEq.respectTransparency.types false in
theorem continuous_cost
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) :
    Continuous (μ.cost i j made) := by
  change Continuous (fun w => μ.cost i j made w)
  simp_rw [Ordnance.ChartBook.Stamp.cost_apply]
  apply continuous_finsetSum
  intro e _
  simp only [MarkCH.std,MarkCH.point,MarkCH.act_of]
  exact continuous_on_of a v t i j e _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
