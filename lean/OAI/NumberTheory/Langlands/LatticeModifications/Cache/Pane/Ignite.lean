module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fire
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.BuildRack
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Tuned
import OAI.NumberTheory.Langlands.Price.Complete

/-! Construction of the rack when safe. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

lemma hop {C D : TriCat} {P₁ P₀ : Price C} {Q₁ Q₀ : Price D}
    (p : P₁.MapBounded P₀ (𝟭 _)) (q : Q₀.MapBounded Q₁ (𝟭 _))
    {f : C ⥤ D} (b : P₀.MapBounded Q₀ f) : P₁.MapBounded Q₁ f :=
  ((p.trans b).of_iso f.leftUnitor |>.trans q).of_iso f.rightUnitor

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post DGCat.instCategoryObj
attribute [local irreducible] Trolley.hull Trolley.rack

variable (d : Day t)
include d

private lemma Day.chord (D : Gleaner x U m) (g : D.Good 1) (q) (k : t.HotY q) :
    Chord (h.glanceX D).rep (h.glanceY D).rep q t.hull.S (t.hull.T q) :=
  (chord_rep ..).mpr (d.sync D g q k)

theorem ignite [RoofLaw] [StoveLaw] (b : Burner t) (s : Spark t) : Fire t := by
  obtain ⟨D,hD⟩ := d.existsLight
  have realize : t.Safe → t.Realizes t.rack := by
    rintro ⟨z,hz,w,hw,f⟩
    obtain ⟨r,⟨pin,u⟩,v⟩ := buildRack (b.hearth hz) (StoveLaw.stove (b.hearth hz))
      (b.auraX D hD.mint hz) (b.auraY D hD.mint hw) (d.chord D hD.mint) (s hz) f
    unfold Trolley.rack
    refine Classical.epsilon_spec ⟨r, ⟨⟨u,fun q k => (v q k).2⟩, ?_, ?_⟩⟩
    · exact fun hz' hw' i => ((both_pins _).mp pin i).mono
        (fun _ => hop (b.linkX hz' hz) (b.linkY hw hw'))
    · exact fun hz' hw' q k => (v q k).1.mono
        (fun _ => hop (b.linkX hz' hz) (b.linkX hz hw'))
  refine ⟨b,s,?_,realize,?_⟩
  · exact fun hz hw => (alarm_src (StoveLaw.stove (b.hearth hz))
      (b.auraX D hD.mint hz) (b.auraY D hD.mint hw) (d.chord D hD.mint)).mpr (s hz)
  · intro safe C g q k
    have r := realize safe
    obtain ⟨z,hz,w,hw,-⟩ := safe
    exact (chord_rep ..).mp (tune (b.hearth hz) (b.auraX C g hz)
      (b.auraY C g hw) (d.chord C g q k) ((both_pins _).mpr (r.boundedS hz hw))
      r.S.some (r.boundedT hz hz q k) (r.T q k).some)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
