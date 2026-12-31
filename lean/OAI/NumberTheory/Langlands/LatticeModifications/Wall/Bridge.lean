module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FullToneAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.InjectBound.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
Extension of the center trace formula to the full coefficient space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory DG Lab MeasureTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] [ChowPointAPI R.k]
    [Orientation R.k] [FlatBasic R.k] [CycleAPI R.k]
    [PostmarkAPI R.p R.k R.n R.E] [J.Valid R.p R.k R.n R.σ]
    [MarkActionLaws R.p R.k R.n R.E]

private lemma pairContinues (f : D.plaques.weights →L[ℂ] ℂ) (m : Corr R.p R.k w [])
    (C : Canvas D) :
    C.Continues
      (f.toLinearMap ∘ₗ MarkCH.echo _ ∘ₗ MarkCH.act D.wtRep m)
      (((Canvas.full D).wider f).toLinearMap ∘ₗ C.echo ∘ₗ MarkCH.act C.rep m) := by
  constructor
  · intro a x
    simp_rw [LinearMap.comp_apply, MarkCH.act_inject]
    exact ((Canvas.full D).wider f).continuous.comp (C.continues_echo.continuous _)
  · intro a x u
    simp only [LinearMap.comp_apply, MarkCH.act_inject, C.continues_echo.inject]
    exact (Canvas.full D).wider_inc _ _

variable {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} [WTProgram R] {V : Venue (orthant σ)}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {p : (A.alcove d).Bounty V} {T : Tariff}

theorem fullTone (st : WTProgram.State A d i j e)
    (ib : WTProgram.InjectBound A d i j e)
    (hp : p.Pays T) (v : V.Staffed) :
    FullTone i j e p := by
  refine ⟨ib.charge st hp v, ?_⟩
  intro f m r X Y h C α
  have c Z := ib.continues (hp.trusted Z v) C
  have dfn := (c X).sub (c Y)
  have he : WTProgram.run A d i j e (p.stamp X) - WTProgram.run A d i j e (p.stamp Y) =
      r • (f.toLinearMap ∘ₗ MarkCH.echo _ ∘ₗ MarkCH.act A.D.wtRep m) :=
    LinearMap.ext h
  rw [he] at dfn
  exact LinearMap.congr_fun (dfn.unique ((pairContinues f m C).smul r)) α

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
