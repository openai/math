module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ValidStage
public import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Restriction to a principal ideal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type}

variable {L : Type} [CompleteLattice L]

/-- Principal ideal as an interval. -/
abbrev Ideal (b : L) := RankIcc (show ⊥ ≤ b from bot_le)

def chop (b x : L) : Ideal b := ⟨x ⊓ b,bot_le,inf_le_right⟩

theorem le_chop {b : L} (x : Ideal b) (y) : x ≤ chop b y ↔ x.val ≤ y :=
  (x.le_def _).trans ⟨fun h => h.trans inf_le_left, fun h => le_inf h x.upper⟩

theorem chop_mono (b : L) : Monotone (chop b) :=
  fun _ _ h => inf_le_inf h le_rfl

variable [Ranked L] [CutOK L]

theorem rk_ideal {b : L} (x : Ideal b) : rk x = rk x.val := by
  rw [RankIcc.rk_eq, rk_bot, sub_zero]

theorem gap_ideal {b : L} (x y : Ideal b) : gap x y = gap x.val y.val := by
  rw [gap,rk_ideal,rk_ideal]; rfl

namespace Ideal

def cutMap (b : L) (F : RMap L) : RMap (Ideal b) where
  img x := ⟨F.img x.val, bot_le,(F.img_le _).trans x.upper⟩
  pre y := chop b (F.pre y.val)
  img_le _ := F.img_le _
  gap_img x y := by
    rw [gap_ideal,gap_ideal]
    exact (F.gap_img _ _).trans (gap_inf_right x.upper _).symm


def cut (b : L) : RMap L →* RMap (Ideal b) where
  toFun := cutMap b
  map_mul' _ _ := RMap.ext _ _ fun _ => rfl
  map_one' := RMap.ext _ _ fun _ => rfl

theorem img_val (b : L) (F : RMap L) (x) :
    ((cut b F).img x).val = F.img x.val := rfl

theorem pre (b : L) (F : RMap L) (y) :
    (cut b F).pre (chop b y) = chop b (F.pre y) :=
  eq_of_forall_le_iff fun _ => by rw [← (cut b F).gc,le_chop,img_val,F.gc,le_chop]

end Ideal

theorem Legal.ideal {x : L} {A : Label D I → RMap L} (v : Legal x A) (b : L) :
    Legal (chop b x) (fun p => Ideal.cut b (A p)) where
  mono p q i j h := by
    rw [Ideal.pre,Ideal.pre]
    exact chop_mono b (v.mono p q i j h)
  zero p h := by rw [Ideal.pre,v.zero p h]
  rev p := by rw [Ideal.pre,Ideal.pre,v.rev p]
  add _ _ _ _ _ _ _ := by rw [← map_mul,Ideal.pre,Ideal.pre,v.add]
  triangle p q r i j k h n y g := by
    simp only [← map_pow, ← map_mul, Ideal.pre, le_chop] at g ⊢
    exact v.triangle p q r i j k h n _ g

variable {Ω : Type} [Preorder Ω] [MeasurableSpace Ω]

def Ideal.grid (G : Grid Ω L) {s : Set Ω} (hs : UpperEvent s) :
    Grid Ω (Ideal (G.cut s)) where
  law := G.law.restrict s
  finiteLaw := inferInstance
  cut e := chop _ (G.cut e)
  cut_univ := RankIcc.ext (show G.cut _ ⊓ _ = _ by simp)
  cut_union {a b} h k := RankIcc.ext <| by
    change G.cut _ ⊓ _ = (G.cut _ ⊓ _) ⊔ (G.cut _ ⊓ _)
    rw [← G.cut_inter (h.union k) hs, union_inter_distrib_right,
      G.cut_union (h.inter hs) (k.inter hs), G.cut_inter h hs,G.cut_inter k hs]
  cut_inter h k := RankIcc.ext <| by
    change G.cut _ ⊓ _ = (G.cut _ ⊓ _) ⊓ (G.cut _ ⊓ _)
    rw [G.cut_inter h k,inf_inf_inf_comm (G.cut _) (G.cut s),inf_idem]
  cut_invalid h := RankIcc.ext <| by
    change G.cut _ ⊓ _ = ⊥
    rw [G.cut_invalid h, bot_inf_eq]
  rk_cut h := by
    rw [rk_ideal]
    change rk (G.cut _ ⊓ _) = _
    rw [← G.cut_inter h hs,G.rk_cut (h.inter hs),measureReal_restrict_apply h.meas]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
