module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
public import OAI.NumberTheory.Langlands.AG.GD.PD
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-! # Eventual PEff cone on a film -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open _root_.CategoryTheory AG Space GD
variable {R : Roster} {S : Shape R} {D : Setting R}

structure Walk (X Y : Film D S) where
  layer : Y.O.Map X.O
  reads : layer.Reads Y.r X.r
  special : Special.Map layer Y.Y X.Y

variable {X Y Z : Film D S}

def Walk.trans (a : Walk X Y) (b : Walk Y Z) : Walk X Z :=
  ⟨_,b.reads.trans a.reads,b.special.trans a.special⟩

def Glows (X : Film D S) (M : EPicR X.Y.gd) : Prop :=
  ∃ V : Screen D S, V.Valid ∧
    ∀ Y : Film D S, V ≤ Y.screen → Charted Y.Y.space →
      ∀ a : Walk X Y, Y.Y.gd.PEff (EPicR.pull a.special.gdMap M)

variable {M N : EPicR X.Y.gd}

lemma Glows.pull (h : Glows X M) (a : Walk X Y) :
    Glows Y (EPicR.pull a.special.gdMap M) := by
  obtain ⟨V,hv,r⟩ := h
  refine ⟨V,hv,fun Z l c b => ?_⟩
  rw [← EPicR.pull_comp, ← b.special.gd_trans]
  exact r _ l c (a.trans b)

lemma Glows.smul (h : Glows X M) {r : ℝ} (hr : 0 ≤ r) : Glows X (r • M) := by
  obtain ⟨V,hv,t⟩ := h
  refine ⟨V,hv,fun Y l c a => ?_⟩
  rw [map_smul]
  exact (t _ l c a).smul hr

lemma Glows.add [ScreenAPI R] [ChartedAPI R.k] [CourtyardAPI R.k] [PDAPI R.k]
    (h : Glows X M) (k : Glows X N) : Glows X (M+N) := by
  obtain ⟨V,hv,t⟩ := h
  obtain ⟨U,hu,r⟩ := k
  obtain ⟨B,hb,v,u⟩ := ScreenAPI.join hv hu
  refine ⟨B,hb,fun Y l c a => ?_⟩
  rw [map_add]
  exact (t _ (v.trans l) c a).add (r _ (u.trans l) c a) (Y.Y.act.fresh.tileBase c)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
