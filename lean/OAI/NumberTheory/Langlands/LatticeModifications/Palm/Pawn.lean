module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.PivotCandle
public import OAI.NumberTheory.Langlands.LatticeModifications.Angle

/-!
# Data for the sustaining argument

Old XP years and their widened replays; also vertical years in a
staggered ray direction. Hypotheses purely elementary/fee side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open Supply Emission PIT Wall Teller XP Keel Filter
open scoped Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

structure Pawn (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) (p : x.Wide) where
  t : Narrow x
  s : ∀ i, (p i).Shade (x i).lamp
  J : UFrame ℕ
  a : ℚ
  A : ℚ
  ε : ℕ → ℚ
  R : ℕ → Roster
  S : ∀ j, Wall.Shape (R j)
  Q : ∀ j, Counter (S j) F
  D : ∀ j, Deposit (m.station U F) (x.wide p m) (Q j)
  v : ∀ j, (Q j).Yaw

namespace Pawn

variable {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  (P : Pawn x U F m p)

@[instance_reducible] def ρ (j) : ℚ →+ (P.Q j).Yaw where
  toFun y := y • P.v j
  map_zero' := zero_smul _ _
  map_add' y z := add_smul y z _

abbrev w := P.t.wide P.s
abbrev V := P.J.bind fun _ => U
abbrev pull : P.V.Reindex U := copiesMap U P.J

abbrev k := (P.w.duo F P.A m).cut

@[instance_reducible] def υ (j) (y) := (P.D j).office.duo.cut (P.ρ j y)

structure Fits (b : x.Buttons) (n : ℕ → ℕ) : Prop where
  t : P.t.Backed U F P.a m b n
  w : P.w.Backed U F P.A m b n
  shade : ∀ᶠ i in U.f, (P.s i).Sound
  wider : P.a < P.A
  ci : P.J.CI
  small : (P.t.pull P.pull).Backed P.V F P.a (m.pull P.pull) (fun j => b j.2) n
  large : (P.w.pull P.pull).Backed P.V F P.a (m.pull P.pull) (fun j => b j.2) n
  fits (j) : (P.D j).Fits b n
  aim (j) : AimsAt F P.A (P.ρ j) (P.Q j).ledger.heading
  limit : Tendsto P.ε P.J.f (𝓝 0)
  nonneg (j) : 0 ≤ P.ε j
  lock (j w) :
    Interlock (m.station U F) (P.υ j) P.k w (Live F P.A w) (P.ε j)
  low {w y} (j) : Live F P.A w y →
    OrdLE (m.station U F) w (P.k y true) (P.υ j 0 true) ∧
    OrdLE (m.station U F) w (P.υ j 0 true) (P.k y true)

end Pawn

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
