module
-- OAI.NumberTheory.EllipticRank changes: visibility via shared pool.
public import OAI.NumberTheory.RankCircuits.Tunnel.Pane
public import OAI.NumberTheory.EllipticRank.Oscillator.Avenue
public import OAI.NumberTheory.RankCircuits.Tunnel.Stub
public import OAI.NumberTheory.RankCircuits.Assembly.Indicator
public import OAI.NumberTheory.RankCircuits.Flags.Flash
public import OAI.NumberTheory.RankCircuits.Tunnel.Rails

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
set_option synthInstance.maxSize 4096

open VF Tunnel HX.Obj ScaleSeq

private theorem origin {G g : Scale} {κ κ' : Sig G} {C : HX G κ} {D : HX G κ'} {V : C.View g} {W : D.View g}
    {b : Bar V W} (k : b.Good) (u : V.carrier.Sub)
    (e : b.fee u =ₐ[G.res g.v] 0) :
    (b.track k).Link (V.flashFlag u) (W.flashFlag (b.send u)) := by
  refine ⟨_,V.projects_flashFlag u,?_,?_⟩
  · have t : b.send.map u.flag = (b.send u).flag := by
      ext1 a; rw [CutMap.cut_map,Sub.cut_flag,Sub.cut_flag]
      split_ifs <;> simp
    rw [t]; exact W.projects_flashFlag _
  · rw [Bar.charge,Sub.indicator_lift _ _ (by legal)]; rtrop [k.gap,k.bot]

namespace Archive

attribute [local instance] avenue

variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.main.C.FullStock]

private theorem free {b} (r : Region z b) (a : r.slot.Good z.main.u)
    (F : z.craft a) (h : z.Afloat a F) :
    r.expense (z.armada _ F) =ₐ[z.main.G.res gS.v] 0 := by
  rtrop -triggers only [r.panel_free a F h,gS_brisk,edge_v (brisk_G z),edge_v (gS_G z)]

variable [Rails] {s : Slot} (l : Low s)

theorem visible_panel (H : z.craft z.mastHigh) (h : z.Afloat z.mastHigh H) :
    z.Visible l (z.Zg.flashFlag (z.armada _ H)) := by
  obtain ⟨F,f,e⟩ := z.shared_pool H h l
  have a : (z.express l).Link (z.into (z.Zg.flashFlag (z.armada _ H)))
      ((z.Pool s).flashFlag (z.main.poolHigh s hiSlot (z.armada _ H))) :=
    origin (Rails.good (z.hReg l)) _ (z.free (z.hReg l) z.mastHigh H h)
  unfold Visible ferry
  rw [(((z.express l).link_iff ..).mp a).2]
  refine ⟨a,?_⟩
  rw [← e]
  exact ⟨_,origin (Rails.good (z.lReg l)) _ (z.free (z.lReg l) (z.mastLow l) F f)⟩

theorem visible_raw : z.RawBaking (fun x => z.Visible l (z.Zdrop x)) := by
  intro u b h e
  let F : z.craft z.mastHigh := z.avenueFerry u b
  change z.Visible l (z.Zdrop (z.Z.flashFlag (z.canal _ F)))
  have j U : z.Zdrop (z.Z.flashFlag U) = z.Zg.flashFlag U :=
    z.Zg.drop_project _ (Sub.flag_fits ..)
  rw [j,z.canal_eq _ F e]
  exact z.visible_panel l F h

end Archive
end OAI.NumberTheory.RankCircuits
