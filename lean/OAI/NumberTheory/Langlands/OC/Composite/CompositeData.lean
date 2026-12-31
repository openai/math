module

public import OAI.NumberTheory.Langlands.OC.Composite.Tablet.TabletLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.OC.RealizationRank
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank

/-!
# Ordinary coordinates through an arithmetic passage
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Composite

variable {I : Type} {U : UFrame I} {s : I → Scale}
variable {R : I → Arith} {S : Arith} (p : Arith.Passage U R S)
variable {d : ∀ i, Data (s i) (R i)}

variable (e : Exhausts U d)

abbrev leaves (d : ∀ i, Data (s i) (R i)) (X : Space (Scale.sigma U s))
    (i : I) : (R i).Bundle :=
  (d i).atom (X.has_slice.some.space i)

include e in
theorem leaves_rank (X : Space (Scale.sigma U s)) :
    Tendsto (fun i => (leaves d X i).rank) U.f (𝓝 X.rank) := by
  refine X.has_slice.some.rank.congr' ?_
  filter_upwards [e.good ⊥] with i hi
  exact (hi.atom_rank _).symm

include e in
theorem leaves_neutral (X : Space (Scale.sigma U s)) :
    ∀ᶠ i in U.f, (leaves d X i).Neutral :=
  (e.good ⊥).mono fun _ hi => hi.neutral _

include e in
theorem ui (X : Space (Scale.sigma U s)) : Arith.UI U (leaves d X) :=
  Arith.UI.of_neutral ⟨_, (leaves_rank e X).eventually_le_const (lt_add_one _)⟩
    (leaves_neutral e X)

def atom (X : Space (Scale.sigma U s)) : S.Bundle :=
  p.lim (ui e X)

def tablet (W : Wire (Scale.sigma U s)) :
    Tablet p d W.space (W.bundle (atom p e)) :=
  W.decorate _ (Tablet p d) (.one p d) Tablet.pair fun X =>
    ⟨X.has_slice.some,leaves d X,fun _ => .mk (.leaf _),p.bridge (ui e X)⟩

theorem atom_rank (X : Space (Scale.sigma U s)) :
    (atom p e X).rank = X.rank :=
  tendsto_nhds_unique (p.bridge (ui e X)).tendsto_rank (leaves_rank e X)

variable [Arith.PairTwistAPI]

def data : Data (Scale.sigma U s) S where
  atom := atom p e
  map A B M := (tablet p e A).limit (tablet p e B) M
  twist m := twist p e m

theorem twistLaw (F : LField) : TwistLaw (twist (F := F) p e) where
  add := twist_add p e
  mono _ _ := twist_mono p e
  deg := twist_degree p e
  sup m n := by
    obtain ⟨x,h⟩ := m.exists_slices
    obtain ⟨y,k⟩ := n.exists_slices
    apply (twist_pair p e h).lub (twist_pair p e k) (twist_pair p e (h.sup k))
    filter_upwards [e.good F] with i hi
    exact hi.twistLaw.sup _ _

theorem good (F : LField) : (data p e).Good F where
  neutral X := (p.bridge (ui e X)).neutral (leaves_neutral e X)
  rank_reg := (atom_rank p e _).trans (Space.rank_reg _)
  twistLaw := twistLaw p e F
  budget {A B} := (tablet p e A).limit_budget (tablet p e B) e
  congr {A B} := (tablet p e A).limit_congr (tablet p e B) e
  id A := (tablet p e A).limit_id e
  add {A B} := (tablet p e A).limit_add (tablet p e B) e
  seq {A B C} := (tablet p e A).limit_seq (tablet p e B) (tablet p e C) e
  tensor {A B C D} := (tablet p e A).limit_tensor (tablet p e B) (tablet p e C) (tablet p e D) e
  braid A B := (tablet p e A).limit_braid (tablet p e B) e
  assoc A B C := (tablet p e A).limit_assoc (tablet p e B) (tablet p e C) e
  lUnit A := (tablet p e A).limit_lUnit e
  rUnit A := (tablet p e A).limit_rUnit e

theorem full : (data p e).Full where
  good := good p e
  incl le A B := (tablet p e A).limit_incl (tablet p e B) e le
  pull le m := twist_pull p e m le
