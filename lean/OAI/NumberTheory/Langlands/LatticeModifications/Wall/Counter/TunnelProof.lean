module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel
import OAI.NumberTheory.Langlands.AG.EPicR.FpqcR
import OAI.NumberTheory.Langlands.AG.ZarSurj.ZarRed
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform
import OAI.NumberTheory.Langlands.AG.EO.Descent

/-! # Tunnels induce good maps -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Space _root_.CategoryTheory

lemma tunnelAPI_of (G : Ground)
    (descent : ∀ {X Y : Space G.k} (H : GD Y) {f : X ⟶ Y} {x}, ZarSurj f →
      EPicR.pull (H.restrictMap f) x ∈ (H.restrict f).weak → x ∈ H.weak) :
    TunnelAPI G := by
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ P Q f r h n
  have cl w x :
      EPicR.pull r.forget (Q.L (f.wd w) - Q.M.cl (f.fee x)) =
      EPicR.pull r.map (P.L w - P.M.cl x) := by rw [map_sub,h.hor,h.cl,map_sub]
  refine ⟨fun i => h.nonneg i,fun i => h.rational i,fun i => h.eff i,h.scalar,?_,?_,?_⟩
  · intro d e hd he dis
    refine Set.disjoint_left.mpr ?_
    intro p a b
    obtain ⟨p,rfl⟩ := n (h.eff hd) a
    obtain ⟨p,rfl⟩ := h.zar.fpqc.pt p
    change p ∈ ptMap r.src ⁻¹' Q.M.supp (f.fee d) at a
    change p ∈ ptMap r.src ⁻¹' Q.M.supp (f.fee e) at b
    rw [h.supp hd] at a
    rw [h.supp he] at b
    exact Set.disjoint_left.mp dis a b
  · intro d w x hd t Z I i a red k
    let p := ((pb i r.src).red Set.univ).ι
    let q := p ≫ pb.fst _ _
    let s := p ≫ pb.snd _ _
    have eq : s ≫ r.src = q ≫ i := by simp [q,s,pb.condition]
    let u := I.restrictMap q
    let v := (u.trans a).lift s eq
    have tr : GD.Transform (v.trans r.forget) (u.trans a) := .ofEq eq rfl
    apply EPicR.inj_fpqc u (GD.ff_restrict ..) ((EO.zarFst i h.zar).red_cover red)
    rw [map_zero,← EPicR.pull_comp,← tr.epicR,EPicR.pull_comp,cl,← EPicR.pull_comp]
    apply t _ (reduced_red _)
    intro z
    rw [ptMap_comp,ptMap_comp]
    change ptMap s z ∈ ptMap r.tgt ⁻¹' P.M.supp d
    rw [← h.supp hd,Set.mem_preimage,← ptMap_comp,eq,ptMap_comp]
    simpa [Farm.supp] using k (ptMap q z)
  · intro w d hd
    apply descent _ h.zar
    change EPicR.pull r.forget _ ∈ _
    rw [cl]
    exact GD.weak_pull r.map hd

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
