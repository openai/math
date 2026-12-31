module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-! Joint wave at a Pane market. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Filter Hold


namespace Market

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} {σ : Tide.Strait t} {c : Trolley h M}
    {p : x.Buttons} {s : ℕ → ℕ}
    (k : Market p s σ c) {v : h.seed} {u : h.tX.Packet} {q : h.tY.Packet}

include k

theorem left (hv : c.HotX v u) : spread σ.left (v.grain.width + u.val.tag.width) :=
  k.lx ▸ hv

theorem right (hq : c.HotY q) : spread σ.right (c.moon.width + q.val.tag.width) :=
  k.ly ▸ hq

theorem sat : h.hedgeY.Grown c.sat :=
  ⟨k.eligible.usage, k.eligible.width,
   1, Eventually.of_forall (fun i => ((x.machine m).bench i).rank_unit.le)⟩

theorem graft : t.fx.Graft t.fy t.face := by
  refine ⟨?_,rfl⟩
  have g := k.ready.good
  simpa [g.left,g.right] using g.ne



theorem staffX : Staffed h.ex U m t.fx := ⟨_,_,k.valid.gx⟩
theorem staffY : Staffed h.ey U m t.fy := ⟨_,_,k.valid.gy⟩
theorem staff : Staffed x U m t.face := ⟨_,_,k.ready.xy.age⟩

theorem wide (hv : c.HotX v u) (hq : c.HotY q) : σ.Wide (c.label v u q) := by
  have a := (k.left hv).1
  have b := (k.right hq).1
  refine ⟨k.graft.white_add a.1 b.1, a.2.trans_le ?_, b.2.trans_le ?_⟩
  · exact Rat.cast_le.mpr (le_add_of_nonneg_right (b.1.nonneg _))
  · exact Rat.cast_le.mpr (le_add_of_nonneg_left (a.1.nonneg _))

theorem wave (hv : c.HotX v u) (hq : c.HotY q) :
    Wave x U m t.face (c.joint v u q) (c.label v u q) (turn c v u q) (weight c v u q) := by
  exact (k.graft.sync m U).swell
    (k.staffX.stack_wave k.staffX.canon v.2 u.ok.toParcel (k.left hv).1.1)
    (k.staffY.stack_wave k.staffY.canon k.sat q.ok.toParcel (k.right hq).1.1)

end Market

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
