module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House.Block
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Filled
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizontal

/-!
# Testing sectors
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Parlor Filter Topology
variable {N C : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable [Abel C] [Tensor C] [Measured C] [LengthComplete C]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m n d : Machine D.P} {E F : N} {w w' : Ctx Noise}

namespace House
variable {H : House g V C}
variable {α : Sb (H.hallWord w E)} {β : Sb (H.hallWord w' F)}

variable (H) in
/-- Calibration property required for Stage laws. -/
structure Tested (pair : H.Pair) : Prop where
  plain {ι : Type} {w : Ctx Noise} {E : N} (r : Roster w E ι) (i) :
    (H.hall w E).Plain ((H.stage pair).sector r i)
  herm {w : Ctx Noise} (m : Matching w) : (m.mean M).IsHermitian
  test {ι : Type} {w : Ctx Noise} {E : N} (r : Roster w E ι) (i)
      {x φ} : (H.hall w E).Hire x φ →
    let y := (H.stage pair).sector r i
    let s := M.eval ((r.mat i).mean M) (M.square x)
    φ y = ↑(rk y * s) ∧ ∀ z, z ≤ y → φ z ≤ ↑(rk z * s)

variable [SurfaceTheorem]
lemma len_slot (H : House g V C) (x) : len C (H.slot x) = 1 := by
  let B := Book.empty g Unit
  have t := Rule.Template.full (B := D.B) D.scene (Panel D.P Shape.one) D.B.coin
  obtain ⟨_,i,h⟩ := B.legal.exists_at
  change len C ((Ctx.leaf x).eval H.slot) = _
  rw [← Sb.rk_top, ← (H.wall (.leaf x)).full B]
  exact ((H.wall (.leaf x)).rk_view B t).trans ((h.weight B.legal t).trans
    ((Rule.weight_full _ _ (D.jewel.positive h.green)).trans D.badge.one))

variable [PriceTheorem] [GrowthTheorem]
variable (b : H.Built) {pair : H.Pair} (t : H.Tested pair)

namespace Built

def horizon : (H.stage pair).Horizons where
  Here := fun {w E} => (H.hall w E).Hire
  total w E := (H.hall w E).total
  semistable h := h.nonpos
  agree h _ a := Clear.hire a b.resident h
  sector h _ r i _ := (t.test r i h).2 _
  pressure p q _ _ ha hb hab J refs :=
    Hire.pressure p q (Clear.seen ha) (Clear.seen hb) hab J (fun x hx => Clear.seen (refs x hx))

include b t

lemma sector {ι : Type} (r : Roster w E ι) (i) :
    (H.hall w E).form ((H.stage pair).sector r i) =
      rk ((H.stage pair).sector r i) • (r.mat i).mean M := by
  refine ((t.plain r i).clear b.resident).eq b.resident
    ((t.herm _).smul (IsSelfAdjoint.all _)) (fun z => ?_)
  rw [M.smul_eval, LinearMap.smul_apply,smul_eq_mul]
  exact (t.test r i ((H.hall _ _).hires z)).1

lemma semistable {ι : Type} (r : Roster w E ι) (i)
    (ha : (H.hall w E).Clear α) (a : α ≤ (H.stage pair).sector r i)
    {Y} (p : M.PSD Y) :
    (H.hall w E).glow Y α ≤ rk α * M.eval ((r.mat i).mean M) Y := by
  obtain ⟨x,rfl⟩ := p.sum_squares
  rw [glow,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (t.test r i ((H.hall _ _).hires (x j))).2 α a
  rwa [ha.square b.resident, EReal.coe_le_coe_iff] at h

variable [TensorMeasured C]

lemma laws : (H.stage pair).Laws where
  amp := b.scales
  len_slot := H.len_slot
  regular_bot w E := (H.hall w E).clear_bot
  regular_top w E := (H.hall w E).clear_top
  regular_inf := Clear.inf
  regular_sup := Clear.sup
  herm h := Clear.herm h b.resident
  g_bot w E := (H.hall w E).form_bot b.resident
  g_top w E := (H.hall w E).form_top b.resident
  semistable h := Clear.nonpos h b.resident
  supermod h k p := Clear.supermod b.resident h k p
  model := by
    intro w E X p
    obtain ⟨d,a,c⟩ := (H.hall w E).degree b.resident p
    refine ⟨d, fun U => ?_⟩
    unfold Stage.extended
    split
    · exact a _ ‹_›
    · exact c _ ‹_›
  usc := fun {w E _} => (H.hall w E).usc b.resident
  regular_push := by
    intro w E F f U h
    have q := ((b.sorts w f).clear b.resident h (H.hall _ _).clear_bot).2
    rw [high,sup_bot_eq] at q; exact q
  regular_pull := by
    intro w E F f U h
    have q := ((b.sorts w f).clear b.resident (H.hall _ _).clear_top h).1
    rw [low,top_inf_eq] at q; exact q
  exchange f _ _ _ h k p := (b.sorts _ f).glow b.resident h k p
  regular_reindex e _ := (b.turns e _).clear b.resident
  g_reindex e _ := (b.turns e _).form b.resident
  regular_rect h k := (b.block h k).1
  g_rect h k := (b.block h k).2
  regular_sector r i := (t.plain r i).clear b.resident
  g_sector := b.sector t
  sector_semistable r i _ _ ha a := b.semistable t r i ha a

end Built
end House
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
