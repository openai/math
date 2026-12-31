module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Crumb
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs

/-!
# Predicates on the board
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} (c : Backdrop T)

open WireSys TimeGroup

/-- Board predicates are fixed under the compact kernel of the backdrop. -/
def board : (duo T).Sub :=
  ⨅ j : Bool, (T.actionAt j).fix {z | map c.q.proj z = 1}

abbrev boards := (board c).sys

theorem mem_board {X} {x : (duo T).pred X} :
    (board c).mem x ↔ ∀ (j : Bool) (z : T.Z), map c.q.proj z = 1 → T.actAt j z x = x := by
  simp only [board, Sub.mem_iInf, RightAct.mem_fix, Set.mem_ofPred_eq]

namespace Workshop

variable [House T]

scoped instance : (boards c).Attained :=
  (Sub.attainClosed_iInf (fun _ => RightAct.attainClosed_fix ..)).attained

scoped instance : (boards c).Independent :=
  (board c).incl.independent
end Workshop

open OrderDual

variable {S : Static} (b : MountOp S B.R)

abbrev Spot (i) := ((boards c).pred (b.spark i))ᵒᵈ

abbrev raw {c : Backdrop T} {b : MountOp S B.R} {i} (d : Spot c b i) :=
  (board c).incl d.ofDual

variable [House T]

theorem boards_mass (i) : (boards c).mass (b.spark i) = 1 := mass_spark T b i

variable {c b} {i j k : Alphabet}

theorem crumb_board (hb : b.Valid) (d : S.Cut i) : (board c).mem (crumb T b d) :=
  (mem_board _).mpr (fun j _ _ => T.mem_const.mp (crumb_const T hb d j) _)

theorem rk_spot (d : Spot c b i) : rk d = 1 - rk d.ofDual := by
  calc rk d = rk (toDual d.ofDual) := rfl
       _ = _ := by
        rw [rk_toDual,Ranked.dualOffset_eq,rk_bot,zero_add,(boards c).rk_top,boards_mass]

theorem one_raw (d : Spot c b i) : rk d = 1 - rk (raw d) :=
  rk_spot d

theorem rk_raw (d : Spot c b i) : rk (raw d) = 1 - rk d := by rw [one_raw, sub_sub_cancel]

variable (c b)

@[instance_reducible]
def spotRack : Rack where
  rank := 1
  rank_spec := Or.inr rfl
  Cut := Spot c b
  rk_top i := by rw [rk_spot, ofDual_top, rk_bot, sub_zero]
  push p d := toDual (b.coach (boards c) p d.ofDual)
  push_refl d := congrArg toDual (b.coach_refl _ _)
  push_trans p q d := congrArg toDual (b.coach_trans _ _ _ _)
  rk_push p d := by rw [rk_spot, ofDual_toDual, b.rk_coach _ (boards_mass c b), ← rk_spot]
  push_top p := congrArg toDual (b.coach_bot _ _)
  push_bot p := congrArg toDual (b.coach_top _ _)
  push_inf p d e := congrArg toDual (b.coach_sup _ _ _ _)
  push_sup p d e := congrArg toDual (b.coach_inf _ _ _ _)

theorem spot_indep {p : Port i k} {q : Port j k} (h : p.Apart q)
    (x : Spot c b i) (y : Spot c b j) :
    rk ((spotRack c b).push p x ⊓ (spotRack c b).push q y) = rk x * rk y := by
  have l := b.rk_coach_inf (boards c) (boards_mass c b) h x.ofDual y.ofDual
  rw [rk_spot, ofDual_inf, rk_spot x, rk_spot y]
  have e := rk_sup_add_rk_inf (b.coach (boards c) p x.ofDual) (b.coach (boards c) q y.ofDual)
  rw [l,b.rk_coach _ (boards_mass c b),b.rk_coach _ (boards_mass c b)] at e
  change 1 - rk (b.coach (boards c) p x.ofDual ⊔ b.coach (boards c) q y.ofDual) = _
  linear_combination -e

/-- Hypothesis for using a mount hereafter. -/
class Braced : Prop where
  valid : b.Valid

variable [Braced b]

abbrev still (d : S.Cut i) : Spot c b i :=
  toDual ⟨crumb T b d, crumb_board Braced.valid _⟩

theorem rk_still (d : S.Cut i) : rk (still c b d) = rk d := by
  rw [one_raw]
  change 1 - rk (crumb T b d) = _
  rw [rk_crumb T Braced.valid,sub_sub_cancel]

variable {c b}

omit [House T] [Braced b] in
theorem spot_ext {x y : Spot c b i} (e : raw x = raw y) : x = y :=
  ofDual.injective ((board c).incl.injective e)

variable (c b)

@[instance_reducible]
def field : Screen S where
  toRack := spotRack c b
  st := still c b
  rk_st d := (rk_still c b d).trans (one_mul _).symm
  st_top := spot_ext (crumb_top T Braced.valid)
  st_bot := spot_ext (crumb_bot T Braced.valid)
  st_inf d e := spot_ext (crumb_inf T Braced.valid d e)
  st_sup d e := spot_ext (crumb_sup T Braced.valid d e)
  st_push p d := spot_ext ((crumb_push T Braced.valid p d).trans
    (b.coach_emb (board c).incl p (still c b d).ofDual).symm)
  indep h x d := by rw [spot_indep c b h, rk_still]

variable {c b}

theorem raw_push (p : Port i j) (x : Spot c b i) :
    raw ((field c b).push p x) = b.coach (duo T) p (raw x) :=
  b.coach_emb (board c).incl p x.ofDual

variable (c b) in
theorem raw_st (d : S.Cut i) :
    raw ((field c b).st d) = crumb T b d := rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
