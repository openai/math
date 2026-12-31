module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Bank
public import OAI.Optimization.Langlands.CellProfit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Optimization.Langlands

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise



abbrev tab (X : Plate) (T : Test₂) {a b : X.obj} (h : a ≤ b) :=
  cellProfit X.c.reg (X.c.d T) h

lemma tab_congr (X : Plate) {a b a' b' : X.obj} (ha : a = a') (hb : b = b') (h h') (T t) :
    tab X T (show a ≤ b from h) t = tab X T (show a' ≤ b' from h') t := by
  subst_vars
  rfl


lemma Emb.tab_eq {X Y : Plate} {f : X.obj → Y.obj}
    (e : Emb X Y f) {a b} (ha : X.c.reg a) (h : a ≤ b) (T t) :
    tab Y T (e.mono h) t = tab X T h t := by
  unfold tab cellProfit rawProfit iSup
  congr 1
  ext v
  constructor
  · rintro ⟨⟨⟨z,l,r⟩,u⟩,rfl⟩
    obtain ⟨x,rfl⟩ := e.onto z (r.trans (e.mono le_top))
    have p := (e.reg x).mp u
    refine ⟨⟨⟨x,e.foot.le.mp l,e.foot.le.mp r⟩,p⟩,?_⟩
    simp only [RankIcc.rk_eq,e.rank,e.d T p,e.d T ha]
  · rintro ⟨⟨⟨x,l,r⟩,u⟩,rfl⟩
    change X.c.reg x at u
    refine ⟨⟨⟨f x,e.mono l,e.mono r⟩,(e.reg x).mpr u⟩,?_⟩
    simp only [RankIcc.rk_eq,e.rank,e.d T u,e.d T ha]

lemma tab_all (X : Plate) (T t) :
    tab X T (bot_le (a := ⊤)) t = rawProfit X.c.reg (X.c.d T) t := by
  unfold tab cellProfit rawProfit iSup
  have d : X.c.d T ⊥ = 0 := by rw [Chart.d,X.c.deg_bot]; rfl
  congr 1
  ext v
  constructor
  · rintro ⟨⟨⟨z,l,r⟩,u⟩,rfl⟩
    exact ⟨⟨z,u⟩, by simp only [RankIcc.rk_eq,d,rk_bot,sub_zero]⟩
  · rintro ⟨⟨z,u⟩,rfl⟩
    exact ⟨⟨⟨z,bot_le,le_top⟩,u⟩, by simp only [RankIcc.rk_eq,d,rk_bot,sub_zero]⟩


lemma Plate.vault (Y : Plate) (y : Y.obj) (h : Y.c.reg y) :
    ∃ (X : Plate) (f : X.obj → Y.obj), Emb X Y f ∧ f ⊤ = y := by
  let f : RankIcc (bot_le (a := y)) → Y.obj := RankIcc.val
  have u : Foot f := ⟨fun x => by rw [RankIcc.rk_eq,rk_bot,sub_zero], fun _ _ => rfl⟩
  exact ⟨Plate.of _ (u.read Y.c h), f, ⟨u.mono,u.rank,u.inf,
    fun z l => ⟨⟨z,bot_le,l⟩,rfl⟩, fun _ => Iff.rfl, fun _ _ => rfl⟩, rfl⟩


end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
