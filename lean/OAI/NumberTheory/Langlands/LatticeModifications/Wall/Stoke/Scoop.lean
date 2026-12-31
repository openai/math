module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body

/-!
# Moving to a venue by an arrow

Even if the venue comes from a ramified change of layer,
read the venue via some ordinary rig shift.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open AG _root_.CategoryTheory Space
variable {R : Roster} {S : Shape R} {O P Q : Layer S}

section
open Shape

variable (f : P.Map O) (g : Q.Map P) {j : Q.Map O}
    {X : Special O} {Y : Special Q} (a : Special.Map j Y X)
    (e : j.sp = g.sp ≫ f.sp)

include e

lemma scoop_ex : ∃ b : Special.Map g Y (venue f X),
    b.map ≫ (proj f X).map = a.map := by
  have c : a.map ≫ X.map = (Y.map ≫ g.sp) ≫ f.sp := by rw [a.over,e,Category.assoc]
  refine ⟨⟨pb.lift _ _ c,rfl,g.le,Y.equivariant.inputs,fun k y h => ?_⟩,rfl⟩
  exact Subtype.ext (Prod.ext
    ((a.equivariant.action ..).trans (X.act.act_congr (Actor.lower_lower ..).symm rfl))
    ((Y.equivariant.trans g.sp_equivariant).action ..))

end


open Ordnance
variable {A : Ordnance S} [ScreenAPI R] {X Y : A.Rig}

def Lifeline (a : X.Arrow Y) : Prop :=
  ∀ L ∈ X.farm.special.gd.positive, EPicR.pull a.special.gdMap L ∈ Y.farm.special.gd.positive

lemma raise (h : A.Body) (X : A.Rig) {V : Screen A.D S} (hv : V.Valid) :
    ∃ (Y : A.Rig) (a : X.Arrow Y), Lifeline a ∧ V ≤ Y.screen := by
  obtain ⟨T,ht,⟨s⟩,le⟩ := ScreenAPI.join (X := X.screen) X.nice.layer hv
  obtain ⟨Y,a,eq,pos⟩ := h.shift _ X.cell s.unit ht
  exact ⟨_,a.rig X.r T.reading (by rw [eq]; exact s.reads),fun _ l => pos l,le⟩

lemma scoop [ScanAPI R] (h : A.Body) {V : Screen A.D S} (hv : V.Valid)
    {f : V.toLayer.Map X.O} (hf : f.Reads V.reading X.r) :
    ∃ (Y : A.Rig) (a : X.Arrow Y) (g : V.Move Y.screen)
      (b : Special.Map g.map Y.farm.special (venue f X.farm.special)),
        Lifeline a ∧ b.map ≫ (proj f X.farm.special).map = a.special.map := by
  obtain ⟨Y,a,pos,g⟩ := raise h X hv
  obtain ⟨g⟩ := g
  have eq : a.map.layer.reed = (g.map.trans f).reed :=
    ScanAPI.unique (X := Y.screen) (p := X.r.scan) Y.nice.layer (ScanAPI.sp X.nice.layer)
      a.reads (g.reads.trans hf)
  obtain ⟨b,hb⟩ := scoop_ex f g.map a.special (congrArg Reed.Map.f eq)
  exact ⟨_,a,g,b,pos,hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
