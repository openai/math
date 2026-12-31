module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune.MixCompare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune.MixExtend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReturnKick
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Flat

/-!
# Tube interface
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Scene

public theorem tubeAPI : TubeAPI where
  compare S b m := (Tune.lastDrop S b (m+1)).imp
    fun _ h _ _ _ _ _ _ hd ht hx hm hr => (h hd ht hx hm hr).compare hd
  relay := by
    intro R S F C C' x z δ hd ht hz
    obtain ⟨c,hc⟩ := S.exists_pass
    have w := hc.window (r:=0) (C:=C) (C':=C') le_rfl hd (by simpa using ht)
    obtain ⟨v,h,e⟩ := w.launch_rendezvous x.size_mer.soft x.attests (y:=z)
      (by simpa using hz)
    have k := w.agrees x.size_mer h
    obtain ⟨y,rfl⟩ := (k.size x.size_mer hd.le).zero
    exact ⟨y,y.attests.unique e,k.symm⟩
  extend := Tune.extend_denom

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
