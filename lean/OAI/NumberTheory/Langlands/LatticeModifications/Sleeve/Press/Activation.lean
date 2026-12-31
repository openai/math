module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pressing
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Engraved

/-!
# Year essentials for engravings
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

open PIT Supply
open Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Rees
variable {r : Cab M P}
variable [Serre.Available.{0}]

namespace Press
variable {e : Staff M} {j : Jubilee P}

open Lighthouse

variable {c : Census} (a : j.Wages r c e)
include a

private lemma posts
    {h} (pos : 0 < h) (l : Log r e j) (w : l.Open (j.duo r e) h) :
    (press r e j).Posts l where
  valid d := by
    have row := a.radiance.row w h ⟨pos, le_rfl⟩
    cases d
    · exact row.left.yaw.live.valid
    · exact row.right.yaw.live.valid
  left z := by
    dsimp only [press]
    rw [booth_left (ha := z)]
    funext b; cases b <;> rfl
  right z := by
    dsimp only [press]
    rw [booth_right (ha := z)]
    funext b; cases b <;> rfl
  live := (a.radiance.ready w h ⟨pos, le_rfl⟩).toLive

theorem engrave : (press r e j).Engraved where
  operating := a.powder.receives.vetted.operating
  paved := a.powder.receives.operational.paved
  wind := a.powder.receives.bank.wind
  sealed := a.powder.receives.sealed
  reins_x := Jubilee.reinsX a.powder a.chest
  reins_y := Jubilee.reinsY a.powder a.chest
  posts := posts a
  neutral {h} pos _ _ l r l' r' u v f :=
    let x := l.trans l'.symm
    let y := r.trans r'.symm
    have w : h ∈ Window h := ⟨pos, le_rfl⟩
    ⟨a.radiance.pays pos pos u v x y f,
      fun t => (a.radiance.natural u v x y h w w f t).symm⟩
  duo := a.pilot.loose
  match_ := rfl
  polish := by
    obtain ⟨_, s⟩ := a.pilot.sales
    exact (a.pilot.engine s).polish
  valid := a.radiance.valid
  px := a.pilot.platform_x
  py := a.pilot.platform_y

end Press

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
