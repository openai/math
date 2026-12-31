module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clearance

/-! Earn Room from the fan and dimension lemmas. -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape

theorem roomLaw (R : Roster) [ChartedAPI R.k] [MeadowQP R.toGround]
    [Clearance R.toGround] : RoomLaw R where
  earn {S l _ X Z} hx hz P {f z} hf := by
    have hL : Charted (S.loft l) :=
      ((MeadowQP.pqp _).openImm loft_open.2).charted
    obtain ⟨s,os,is,hs⟩ := Clearance.qf (G := R.toGround) (hz.prod hL) hx hf
    let i (T : Space R.k) := prod.lift (𝟙 T) (toPt T ≫ S.loftOrigin l)
    refine ⟨_,os.preimage (continuous_ptMap (i Z)),?_,?_⟩
    · rw [Set.mem_preimage, ← bpt_comp]
      exact is
    intro n Y W hy Q u p v hu sq w hw
    let j := prod.lift (prod.fst ≫ v) (prod.snd (Y := S.loft l))
    have cw := hy.pullback hz hx sq
    obtain ⟨g,gen,e,d⟩ := Clearance.free cw loft_open.2 (ptMap (i W) w)
    have fst : ptMap prod.fst (ptMap (i W) w) = w := by
      rw [← ptMap_comp]
      exact ptMap_id w
    rw [fst] at e d
    have h0 : ptMap j (ptMap (i W) w) ∈ s := by
      rw [← ptMap_comp]
      change ptMap (v ≫ i Z) w ∈ s
      rw [ptMap_comp]
      exact hw
    have inS := (gen.map (continuous_ptMap j)).mem_open os h0
    have hq := hs hy (hu.fan_pb l sq).flip g inS
    refine ⟨ptMap (Q.nozzle l p) g, ?_, ?_⟩
    · rw [← ptMap_comp,Q.nozzle_src,ptMap_comp,e]
    · rw [← ptMap_comp,Q.nozzle_tgt]
      exact d.trans hq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
