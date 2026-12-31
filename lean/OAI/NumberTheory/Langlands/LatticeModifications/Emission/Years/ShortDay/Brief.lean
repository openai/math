module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Earned
public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.HallGreen
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestShort

/-! # Licence for ShortDay -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
open Supply

attribute [local instance]
  SiestaLaw.proved haveCanvasLaw haveCastLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
    {d : Deck U} {F : Face} {m : T.Records}

theorem ShortDay.briefVetted (h : x.ShortDay U p s d F m) :
    x.Vetted U s F m := by
  exact ⟨(SiestaLaw.sheen h).1.toProduction,(SiestaLaw.sheen h).2⟩

theorem ShortDay.brief (h : x.ShortDay U p s d F m) :
    x.Earned U s F m := by
  have j := h.briefVetted.production
  refine ⟨h.briefVetted.exhibit,?_,?_⟩
  · intro w c
    have f : (x.screen U F m).Fertile c :=
      ⟨j.valid.ready,j.valid.tiny c,j.quiet c,j.plants c⟩
    have r := f.dense ⟨w,(SiestaLaw.green h c).basic⟩
    refine ⟨fun _ => r.ready.complete c, ?_⟩
    intro D _ q _ _ _ _ h f f' i
    let V : F.cone.Venue := { C := D, P := ⟨q,fun _ => 0⟩ }
    exact Screen.Detects.unique r.detects (V := V) h f f' i.some
  intro P
  obtain ⟨⟨e,c⟩,a,_,pair⟩ := FullTest.short P h
  exact ⟨e,c,Bonus.Port.Extension.extendFull j.valid (SiestaLaw.green h)
    a (fun π z => (pair π z).toPair) c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
