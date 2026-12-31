module

public import OAI.NumberTheory.Langlands.Low.Spires.Lofts
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Lifting passive cuts into the active cloud through the limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Spires

open scoped Ac
open Filter
open scoped Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  [LocalLimitsKit.{0,0}]
  {I : Type} (U : UFrame I) {B : I → Cloud} [∀ i, (B i).Central]
  {u : I → Units} (A : ∀ i, System (B i) (u i))

local notation "see" => U.pass B
variable {X Y : (U.brew B).N} {c d : ℝ}

local notation "R" => recipe U A
local notation "P" => LocalRecipe.plan R
local notation "F" => zoom U A
local notation "W" => eval F
local notation "S" => stitch U A

local notation "G" => U.brew B
local notation "J" => Wires.eval (Cloud.W G) d

variable (hd : 0 < d)

abbrev place (s : RawCut U A d X) : Sb (J X) :=
  U.bsub B d X (fun i => (A i).light.cut hd (s i))

theorem place_len (s : RawCut U A d X) :
    (len _).sb (place U A hd s) = (len _).sb (S s) := by
  refine tendsto_nhds_unique (U.bsub_len B d X _) ((stitch_len U A s).congr' ?_)
  apply Eventually.of_forall
  intro i
  simp only
  rw [← div_left_inj' hd.ne', div_div, ← (u i).depth_eq]
  exact ((A i).light.len_cut_div hd (s i)).symm

omit [LocalLimitsKit] in
private theorem place_inf (s t : RawCut U A d X) :
    place U A hd (fun i => s i ⊓ t i) = place U A hd s ⊓ place U A hd t := by
  unfold place
  rw [← U.bsub_inf]
  apply congrArg
  funext i
  exact ((A i).light.link hd).e.app_inf (s i) (t i)

def put (p : Sb (W d X)) : Sb (J X) :=
  place U A hd ((onto U A p).choose)

local notation "κ" => put U A hd

private theorem place_le (s t : RawCut U A d X) (h : S s = S t) :
    place U A hd s ≤ place U A hd t := by
  rw [← inf_eq_left]
  apply (len_faithful _).sb_eq inf_le_left
  rw [← place_inf, place_len, place_len, stitch_inf, h, inf_idem]

theorem put_stitch (s : RawCut U A d X) :
    κ (S s) = place U A hd s :=
  le_antisymm (place_le U A hd _ _ (onto U A (S s)).choose_spec)
    (place_le U A hd _ _ (onto U A (S s)).choose_spec.symm)

theorem put_len (p : Sb (W d X)) : (len _).sb (κ p) = (len _).sb p := by
  obtain ⟨s, rfl⟩ := onto U A p
  rw [put_stitch, place_len]

theorem put_top : κ (⊤ : Sb (W d X)) = ⊤ := by
  rw [← stitch_top, put_stitch, place, ← U.bsub_top]
  exact U.bsub_congr_ae _ _ _ (.of_forall fun i => ((A i).light.link hd).e.app_top)

theorem put_bot : κ (⊥ : Sb (W d X)) = ⊥ := by
  rw [← stitch_bot, put_stitch, place, ← U.bsub_bot]
  exact U.bsub_congr_ae _ _ _ (.of_forall fun i => ((A i).light.link hd).e.app_bot)

theorem put_inf (p q : Sb (W d X)) : κ (p ⊓ q) = κ p ⊓ κ q := by
  obtain ⟨s, rfl⟩ := onto U A p
  obtain ⟨t, rfl⟩ := onto U A q
  rw [← stitch_inf, put_stitch, put_stitch, put_stitch, place_inf]

theorem put_sup (p q : Sb (W d X)) : κ (p ⊔ q) = κ p ⊔ κ q := by
  obtain ⟨s, rfl⟩ := onto U A p
  obtain ⟨t, rfl⟩ := onto U A q
  rw [← stitch_sup, put_stitch, put_stitch, put_stitch]
  unfold place
  simp only [Flame.cut_sup, U.bsub_sup]

theorem put_push (f : Mor X Y) (p : Sb (W d X)) :
    κ (((W d).map f).push p) = ((J).map f).push (κ p) := by
  obtain ⟨s, rfl⟩ := onto U A p
  rw [← stitch_push, put_stitch, put_stitch]
  unfold place
  rw [← U.bedge_map, ← U.bsub_push]
  apply U.bsub_congr_ae
  exact .of_forall fun i => ((A i).light.link hd).e.app_map ((see i).map f) (s i)

theorem put_pull (f : Mor X Y) (p : Sb (W d Y)) :
    κ (((W d).map f).pull p) = ((J).map f).pull (κ p) := by
  obtain ⟨s, rfl⟩ := onto U A p
  rw [← stitch_pull, put_stitch, put_stitch]
  unfold place
  rw [← U.bedge_map, ← U.bsub_pull]
  apply U.bsub_congr_ae
  exact .of_forall fun i => ((A i).light.link hd).e.app_pre ((see i).map f) (s i)

theorem put_cyl (p : Sb (W d X)) (Y : (G).N) :
    κ (box F p ⊤) = (G).R.cyl Y (κ p) := by
  obtain ⟨s, rfl⟩ := onto U A p
  erw [← stitch_top U A d Y, ← stitch_box, put_stitch, put_stitch]
  unfold place
  rw [← U.bsub_cyl]
  apply U.bsub_congr_ae
  exact .of_forall fun i => ((A i).light.link hd).e.app_cyl (see i Y) (s i)

def emb : (port F hd).Emb ((G).R.port hd) where
  app := κ
  app_top := put_top U A hd
  app_bot := put_bot U A hd
  app_inf := put_inf U A hd
  app_sup := put_sup U A hd
  app_map := put_push U A hd
  app_pre := put_pull U A hd
  app_cyl Y _ p := put_cyl U A hd p Y
  rk_app p := congrArg (· / d) (put_len U A hd p)

private theorem eval_map (f : Mor X Y) :
    (W d).map f = (P).map (W d X) (W d Y)
      (fun i => (eval (A i).F _).map ((see i).map f)) := rfl

private theorem stitch_graph (a : ℝ) :
    stitch U A (X := bip X X) (fun i => (eval (A i).F _).graphSb (tau ((u i).depth a) _)) =
      (W d).graphSb (tau a (W d X)) := by
  rw [AF.graphSb_as_ker, eval_map, eval_map, ← (R).map_tau, ← (P).map_seq, ← (P).map_sub,
    ← (P).sub_ker]
  simp only [AF.graphSb_as_ker]
  rfl

theorem map_tau (a : ℝ) (X : (G).N) :
    (emb U A hd).map (tau a (W d X)) = tau a (J X) := by
  suffices h : κ ((W d).graphSb (tau a (W d X))) = (J).graphSb (tau a (J X)) from
    (J).graphSb_le_graphSb.mp (((emb U A hd).graph _).symm.trans h).le
  rw [← stitch_graph, put_stitch, place, ← U.bedge_tau, ← U.bsub_graph]
  apply U.bsub_congr_ae
  refine .of_forall fun i => (((A i).light.link hd).e.graph _).trans ?_
  exact congrArg _ ((A i).light.map_tau hd a _)

theorem down_push (hc : 0 < c) (h : c ≤ d) (p : Sb (W d X)) :
    put U A hc ((down (F X) h).push p) = ((G).W.down h X).push (κ p) := by
  obtain ⟨s, rfl⟩ := onto U A p
  rw [← stitch_down_push, put_stitch, put_stitch]
  unfold place
  rw [← U.bedge_down, ← U.bsub_push]
  exact U.bsub_congr_ae _ _ _ (.of_forall fun i => (A i).light.down_push hc h (s i))

theorem down_pull (hc : 0 < c) (h : c ≤ d) (p : Sb (W c X)) :
    κ ((down (F X) h).pull p) = ((G).W.down h X).pull (put U A hc p) := by
  obtain ⟨s, rfl⟩ := onto U A p
  rw [← stitch_down_pull, put_stitch, put_stitch]
  unfold place
  rw [← U.bedge_down, ← U.bsub_pull]
  exact U.bsub_congr_ae _ _ _ (.of_forall fun i => (A i).light.down_pull hc h (s i))

end OAI.NumberTheory.Langlands.Low.Spires
