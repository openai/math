module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Continuous
import OAI.NumberTheory.Langlands.Plaques.AngleWeightBound
import OAI.NumberTheory.Langlands.Plaques.StoneFlood

/-!
# Cost from coin prices
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Lab WTProgram _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    [R.Valid] [Subsingleton R.I] [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [PostmarkAPI R.p R.k R.n R.E] [ProperCancel (Space R.k)] [ChowPointAPI R.k]
    [MarkActionLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
    [WTProgram R] [WTInjectAPI R]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {μ : (A.alcove d).Stamp}
    (a : A.WTReady) (v : d.Valid) (t : (A.alcove d).Trusted μ)
    {i : R.I} {j : ℕ}
    {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}

include a v t

theorem norm_cost {B : ℝ}
    (c : ∀ U, A.D.Coin U →
      ∀ hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small,
        ‖μ.cost i j made (A.D.plaques.chip hs)‖ ≤ B)
    (w : A.D.plaques.weights) :
    ‖μ.cost i j made w‖ ≤ 4 * B * ‖w‖ := by
  refine Plaques.norm_via_fixed_chips R.JBox_co.isCompact
    (continuous_cost a v t i j made) ?_ ?_ w
  · intro k hk z
    have e : R.wtDiag (k i) = k := by
      funext l
      rw [Subsingleton.elim l i]
      rfl
    have q : A.D.plaques.rep k z = A.D.wtRep (k i) z :=
      congrArg (fun j => A.D.plaques.rep j z) e.symm
    rw [q, Ordnance.ChartBook.Stamp.cost_apply, Ordnance.ChartBook.Stamp.cost_apply,
      MarkCH.std_invariant _ (R.mem_JBox.mp hk i)]
  · intro s hs h
    let g := A.D.plaques
    have e := g.diagram_preimage_extend (g.sub hs)
    have goal : ∀ he : g.diagram ⁻¹' g.extend s ∈ g.small,
        ‖μ.cost i j made (g.chip he)‖ ≤ B :=
      c _ ⟨g.clopen_extend (g.sub hs),g.extend_fixed h⟩
    rw [e] at goal
    exact goal hs

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
