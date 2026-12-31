module

public import OAI.NumberTheory.Langlands.OpArray
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.Score.ScoreDual
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Separation for the opposite category

P1 permanence under reversal, via annihilators and reversed requests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open OrderDual

variable {C : Ac} [Abel C] [Abel C.op] [Measured C]
  {E : C} {I J K : Type*} [Finite I] [Finite J] [Finite K]

namespace Sb

def opRankHom (E : C) : RankHom (Sb E)ᵒᵈ (Sb E.op) where
  toFun V := (ofDual V).op
  map_top' := op_bot E
  map_bot' := op_top E
  map_inf' _ _ := op_sup ..
  map_sup' _ _ := op_inf ..
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' V := by
    change rk (ofDual V).op = _ * rk (toDual (ofDual V))
    rw [rk_toDual, Ranked.dualOffset_eq, rk_bot, rk_top, zero_add, one_mul, rk_eq, len_sb_op]
    rfl

def arrayOpHom (X : I → C) : RankHom (Sb (bipro X))ᵒᵈ (Sb (bipro fun i => (X i).op)) :=
  (bipro.opIso X).rankHom.comp (opRankHom _)

end Sb

namespace Score

@[simp] theorem nd2_dual {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F G : Score L) :
    F.dual.nd2 G.dual = F.nd2 G := by
  rw [nd2, nd2, d2_dual, ← toDual_bot, rk_toDual, Ranked.dualOffset_eq, rk_bot, zero_add,
    sub_zero]

variable [LengthComplete C]

section
variable {X : I → C} (F G : Score (Sb (bipro X)))

def arrayOp : Score (Sb (bipro fun i => (X i).op)) :=
  (Sb.arrayOpHom X).mapScore F.dual

@[simp] theorem ge_arrayOp (t : ℝ) :
    F.arrayOp.ge t = (F.gt (-t)).arrayOp := rfl

theorem InRange.arrayOp {F : Score (Sb (bipro X))} {a b} (h : F.InRange a b) :
    F.arrayOp.InRange (-b) (-a) :=
  h.dual.mapScore _

@[simp] theorem nd2_arrayOp :
    F.arrayOp.nd2 G.arrayOp = F.nd2 G := by
  have hs : 0 < (Sb.arrayOpHom X).scale := by
    change 0 < (1 : ℝ) * 1
    simp
  rw [arrayOp, arrayOp, RankHom.nd2_mapScore _ hs, nd2_dual]

end

variable (F : Score (Sb (copies I E)))

theorem arrayOp_tile (e : J ≃ K × I) :
    (F.tile e).arrayOp = F.arrayOp.tile e :=
  Score.ext (funext fun _ => by simp only [ge_arrayOp, gt_tile, ge_tile, Sb.arrayOp_tile])

theorem arrayOp_replicate (J : Type*) [Finite J] :
    (F.replicate J).arrayOp = F.arrayOp.replicate J :=
  arrayOp_tile ..

@[simp] theorem switch_arrayOp :
    F.arrayOp.switch = F.switch := by
  rw [switch, switch, ← arrayOp_replicate, ← arrayOp_tile, nd2_arrayOp]

theorem arrayOp_act [QLinear C] (g : MatIso I J) :
    (g.act F).arrayOp = g.invTranspose.act F.arrayOp :=
  Score.ext (funext fun _ => by simp only [ge_arrayOp, MatIso.gt_act, MatIso.ge_act,
    Sb.arrayOp_onCut])

end Score

variable [LengthComplete C] [QLinear C]

namespace SepReq

def reflected (p : SepReq I) : SepReq I :=
  ⟨p.k, p.pos, p.g.invTranspose⟩

theorem disp_arrayOp (p : SepReq I) (F : Score (Sb (copies I E))) :
    p.disp F.arrayOp = p.reflected.disp F := by
  rw [disp, disp, ← Score.nd2_arrayOp (F.replicate _), ← Score.arrayOp_replicate,
    Score.arrayOp_act]
  rfl

end SepReq

theorem SepAt.op {n : ℕ} {ε : ℝ} (h : SepAt C n ε) : SepAt C.op n ε := by
  classical
  intro s hc hu
  obtain ⟨E, F, hE, hF, hsw, hd⟩ := h (s.image SepReq.reflected)
    (le_trans (Nat.cast_le.mpr Finset.card_image_le) hc) (by
      intro _ hm
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      exact (hu p hp).invTranspose)
  refine ⟨E.op, F.arrayOp, hE, ?_, ?_, fun p hp => ?_⟩
  · simpa only [neg_neg] using hF.arrayOp
  · rwa [Score.switch_arrayOp]
  · rw [SepReq.disp_arrayOp]
    exact hd p.reflected (Finset.mem_image_of_mem _ hp)

theorem Separating.op (h : Separating C) : Separating C.op :=
  fun ε hε => (h ε hε).mono fun _ h => h.op

end OAI.NumberTheory.Langlands
