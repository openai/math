module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Wrap
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Tuning
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Ignite
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Sunrise
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Glass
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Chime

/-! The station activation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand


-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

private theorem loud (w : Weather t) (d : Day t) (f : Fire t) (s : t.Safe) :
    Fanfare.Loud t := by
  obtain ⟨v⟩ := d.voucher
  obtain ⟨_,m⟩ := d.existsLight
  obtain ⟨A⟩ := w.glass m.mint
  have x (a q) (h : t.HotY q) : A.X.Fat t.Ω (Fanfare.strikeT t a q) :=
    A.fatX (q := ⟨_,h⟩) (v.X a q h)
  have y (a p) (h : t.HotX a p) : A.Y.Fat t.Ω (Fanfare.strikeS t a p) :=
    A.fatY (a := ⟨_,_,h⟩) (v.Y a p h)
  exact {
    voucher := ⟨v⟩
    realizes := f.realizes s
    tail := w.tail
    pealS _ _ h := pealsFat A.gy (y _ _ h) A.sy
    clearS _ _ _ _ h k :=
      have b := quietFat A.gy (y _ _ h) (y _ _ k)
      ⟨b.1.1,b.2.2⟩
    pealT _ _ h := pealsFat A.gx (x _ _ h) A.sx
    clearT a z _ h :=
      have b := quietFat A.gx (x a _ h) (x z _ h)
      ⟨b.1.1,b.2.2⟩
  }


theorem fest [RoofLaw] [StoveLaw] [Fanfare.TuningLaw] [Fanfare.BellLaw]
    (w : Weather t) (r : t.Rented) : Wrap t := by
  have d := sunrise w r
  have f : Fire t := by
    apply ignite d w.burner
    intro z h q k
    obtain ⟨_,_,v⟩ := w.perch
    obtain ⟨_,_,i,_,b⟩ := Fanfare.BellLaw.tolls v d.voucher.some k
    exact ⟨_,(b z h).2,i⟩
  exact ⟨d, f, loud w d f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
