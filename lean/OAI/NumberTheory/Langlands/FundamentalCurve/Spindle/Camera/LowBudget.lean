module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.ScreenCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Budget
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Peel
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.BeamLimits

/-!
# Pre-stage for the hull Grand
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

variable (w)

abbrev primary (c i) := a.pre (broadcast M U w) c i

abbrev before (c i) := Plate.of _ (a.primary w c i)

abbrev primary_ok (c i) := a.qualified (broadcast M U w) c i

abbrev stage (l r : Col) (i : I) : Scene where
  X := a.before w l i
  Z := a.before w r i
  L := a.before w (l.plus r) i
  iX := bip.inl.push
  iZ := bip.inr.push
  n := (a.roll w r i).n
  F := a.chain w r i
  regular := (a.primary_ok w r i).reg

open bip

private lemma embed {i c d f g h j}
    (s : Tied (a.spool w i).s c d f g) (t : Tied (a.spool w i).s d c h j)
    (e : f ≫ₐ h = aid _) (b : g ≫ₐ j = aid _) :
    Emb (a.before w c i) (a.before w d i) f.push := by
  have m : f.Monic := .of_seq (g := h) (by rw [e]; intro x y; simp)
  have k (x) : rk (f.push x) = rk x := (len C).sb_push_monic m x
  refine ⟨f.push_mono,k,m.push_inf,fun y hy => ⟨f.pull y,(f.push_pull _).trans
    (inf_eq_left.mpr (hy.trans (Mor.push_le_range ..)))⟩,fun x => ⟨fun hx => ?_,s.reg⟩,fun x hx => LinearMap.ext (fun Y => ?_)⟩
  · have u := t.reg hx
    rw [← Mor.seq_push,e,Mor.aid_push] at u
    exact u
  change (a.primary w d i).deg _ _ = (a.primary w c i).deg _ _
  rw [primary,primary,a.income,a.income,s.eq b hx,k]

lemma stage_valid (l r i) : (a.stage w l r i).Valid where
  embX := a.embed w (Tied.left _ l r) (Tied.projLeft ..) (inl_fst ..) (inl_fst ..)
  embZ := a.embed w (Tied.right _ l r) (Tied.projRight ..) (inr_snd ..) (inr_snd ..)
  inf := by
    apply bot_unique
    rintro _ ⟨⟨x,_,rfl⟩,⟨y,_,e⟩⟩
    have : x = 0 := by simpa using congrArg (fun z => fst.act z) e.symm
    simp [this]
  sup := (bipSpread ⊤ ⊤).symm.trans (by ext; simp)
  strict := by
    change (a.primary w _ i).deg _ = (a.primary w _ i).deg _ + (a.primary w _ i).deg _
    simp [primary,a.top_pre]
  grade_size := by
    have : Nonempty (a.sceneIdx w i) := by
      by_contra e
      have := not_nonempty_iff.mp e
      simpa using a.sum_mass w i
    exact ((a.idx w r i).symm this.some).pos

variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]
variable [Axial S] [EnergyTheory.{0}]

omit [Fintype Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]
  [Axial S] [EnergyTheory.{0}] in
lemma light (c σ) : Light U (fun _ => 1) (a.before w c) (A σ) := by
  refine ⟨_,a.chain w c,a.primary_ok w c,?_,?_⟩
  · simp only [one_mul]
    exact a.w_cold _ c (A_pos σ)
  · simp only [one_mul]
    exact a.fourth_fee (w := w) 1 Prod.snd c _

lemma rent_floor (c) : Floor U (fun _ => 1) (a.rentH (broadcast M U w) c) := by
  intro P _ Q _
  simp only [one_mul]
  exact a.floor_cost (w := w) 1 Prod.snd c P Q

lemma budget (l r σ) : Budget U (fun _ => 1) (a.stage w l r) M.kappa σ
    (Fintype.card l.pos) (Fintype.card l.pos * a.cost w σ) where
  pos _ := zero_lt_one
  rank := tendsto_const_nhds.congr fun i => by
    change _ = 1 * rk (⊤ : Sb (l.eval (w.eval (a.X i))))
    rw [one_mul,Sb.rk_top,a.size]
  valid := a.stage_valid w l r
  ambient := ⟨_,a.pre_ax (broadcast M U w) _,a.rent_floor w _⟩
  core := ⟨_,a.pre_ax (broadcast M U w) _,a.rent_floor w _,by
    simp only [one_mul]; exact a.cost_lim w l σ⟩
  total T := tendsto_const_nhds.congr fun i => by
    change 0 = 1 * (a.pre (broadcast M U w) l i).deg ⊤ T
    simp [a.top_pre]
  light := a.light w l σ
  finite i := (a.high_ax (broadcast M U w) r i).finite _ (A_pos σ)
  bound := by
    simp only [one_mul]
    exact a.high_bounded (w := w) 1 Prod.snd r (A_pos σ)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
