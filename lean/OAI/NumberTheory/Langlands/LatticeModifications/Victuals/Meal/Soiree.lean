module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Clean

/-!
# The pressure forge with bell bias
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open Wall Insertion
open Link

variable {R : Roster} {S : Shape R} {Z W J C A I : Type*} [Fintype A]
    (D : Dialect J C A I)
    [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]

def showpiece (s : Z → Chime A I) : Forge Z J C :=
  ⟨fun z => (s z).grid D⟩

variable {D} [Nonempty C] [LinearOrder I] [Fintype I]

lemma decorous {m : Bean W (Option A) I} {P u}
    {T : Till S Z} (good : T.Good)
    (clean : D.Clean m P u) (law : m.Law)
    {s : Z → Chime A I} (reg : ∀ z, (s z).Regular)
    {f : Z → W} (read : ∀ z, (s z).x = marks m u (f z))
    {B L : Option A → T.Horizon} {M : T.Horizon} (bill : ∀ v, D.j • B v + L v = M)
    (bell : ∀ v, T.Etch (B v) (fun z => (s z).bell v) {z | (s z).bell v < 2 * D.D})
    (x : ∀ v i, T.Etch (L v) (fun z => (s z).x v i) {z | m.Guard (f z) v i}) :
    (showpiece D s).Good T (fun _ => D.σ • M) D.τ where
  nonneg := clean.small_.tau
  etch j c := by
    obtain ⟨⟨v, i⟩, rfl⟩ := D.label.symm.surjective c
    let q := D.label.symm (v, i)
    let U := (showpiece D s).zone D.τ j q
    have cut : U ⊆ {z | (s z).bell v < 2 * D.D} := by
      intro z hz
      have test := clean.test law (f z)
      rw [← read z] at test
      exact ((reg z).low clean.toFit test (j := j) (i := i) hz).trans_lt
        (by linarith only [clean.depth])
    have guard : U ⊆ {z | m.Guard (f z) v i} := by
      intro z hz
      refine law.guard (v := v) clean.trial (marks_between m clean.trial.money _) ?_ v
      rw [← read z]
      exact clean.small_.near_of_close hz
    have cd : Till.Cash (v.elim 0 (fun _ => D.D)) := by
      cases v
      · exact .zero
      · exact clean.cash.D
    have left := (((bell v).mono cut).add
        (good.etch_const cd.neg)).smul clean.cash.j D.pos.le
    have right := ((x v i).mono guard).add (good.etch_const (clean.cash.T v i).neg)
    have tilt := ((left.add right).smul clean.cash.σ clean.small_.sigma.le).add
      (good.etch_const (clean.cash.δ.mul (.nat (Shift.weight j q))))
    rw [add_zero, add_zero, add_zero, bill] at tilt
    refine Eq.mpr (congrArg (fun g => T.Etch _ g U) ?_) tilt
    funext z
    exact D.cost_label ((s z).tune D) (s z).x j v i

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
