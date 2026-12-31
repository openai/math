module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.ReedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig.PSC
public import OAI.NumberTheory.Langlands.AG.GD.Crystal

/-!
# Partial plaque Hasse criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Rain Ordnance

namespace Clasp

variable {R : Roster} {S : Shape R} {A : Ordnance S} (c : Clasp S)

abbrev stage : Stage (S.atlasAct c.l) :=
  ⟨c.Z,c.f,_,_,(Reed.ofAction c.act).e⟩

abbrev baseStage (X : A.Rig) : Stage (S.atlasAct X.O.level) :=
  ⟨_,_,_,_,X.farm.special.equivariant_base⟩

variable (X : A.Rig) (h : (X.O.level : ℕ∞) ≤ c.l)

/-- Special model at marked data, framed. -/
abbrev hearth :=
  (baseStage X).pull (c.stage.equivariant.trans (S.equivariant_forget h))

/-- Pullback projection to special model. -/
abbrev leave : (c.hearth X h).space ⟶ X.farm.special.space :=
  pb.fst ..

def leaveMap : GD.Map (c.hearth X h).gd X.farm.special.gd (c.leave X h) :=
  ((baseStage X).pull_equivariant (c.stage.equivariant.trans (S.equivariant_forget h))).map

/-- Projection to screen marked data. -/
def wall : (c.hearth X h).space ⟶ c.markedSpace X.screen h :=
  pb.lift (c.leave X h ≫ X.farm.special.map) _ (pb.condition ..)

def home (δ : A.D.Stone) : Set (c.hearth X h).space.Pt :=
  ptMap (c.wall X h) ⁻¹' c.locus X.screen h δ

def key (B : Set R.I) (δ : A.D.Stone) : Set (c.hearth X h).space.Pt :=
  ptMap (c.wall X h) ⁻¹' c.stratum X.screen h B δ

/-- Test in exact basic slots on `s`. An equivariant section of a positive
power on the orbit closure in this partial plaque neighborhood, nonvanishing
at this orbit. Using `LitOn` (sections interpreted in the equivariant Picard
group tensored with ℝ). -/
def Fires (s : Set X.farm.special.space.Pt) (B : Set R.I)
    (L : EPicR X.farm.special.gd) : Prop :=
  ∀ δ, ∀ y ∈ c.key X h B δ, ptMap (c.leave X h) y ∈ s →
    (c.hearth X h).gd.LitOn
      (c.home X h δ ∩ (c.hearth X h).gd.hull {y})
      (EPicR.pull (c.leaveMap X h) L) y

end Clasp

namespace Ordnance.Rig

variable {R : Roster} {S : Shape R} {A : Ordnance S} (X : A.Rig)

def Catches (s : Set X.farm.special.space.Pt) (L : EPicR X.farm.special.gd) : Prop :=
  RealCoeff.Rational L ∧
    ∀ B : Set R.I, ∃ (c : Clasp S) (h : (X.O.level : ℕ∞) ≤ c.l),
      Charted c.Z ∧ c.Firm B ∧ c.Fires X h s B L

end Ordnance.Rig

namespace Clasp
variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {c : Clasp S} {X : A.Rig} {h : (X.O.level : ℕ∞) ≤ c.l}
  (t : c.Taut X.screen h)

lemma key_subset {B δ} : c.key X h B δ ⊆ c.home X h δ :=
  fun _ mem => c.stratum_subset _ _ _ _ mem

include t

lemma Taut.isOpen_home (δ) : IsOpen (c.home X h δ) :=
  (t.isOpen δ).preimage (continuous_ptMap _)

lemma Taut.stable_home (δ) :
    (c.hearth X h).gd.Stable (c.home X h δ) := by
  let G := (c.hearth X h).gd
  intro z
  obtain ⟨P,a,rfl⟩ := Prism.of_point z
  suffices go : ∀ b : G.arr P.R, point (G.src.app b) P.star ∈ c.home X h δ →
      point (G.tgt.app b) P.star ∈ c.home X h δ by
    rw [ptMap_point,ptMap_point]
    have d := go (G.inv.app a)
    rw [src_inv,tgt_inv] at d
    exact ⟨go a,d⟩
  rintro ⟨y,b,hb⟩
  rw [home, Set.mem_preimage, Set.mem_preimage, ptMap_point, ptMap_point]
  exact t.stable _ _ _ ⟨_,b,hb⟩ (hb.lower _)
    (X.farm.special.equivariant.act _ _ _).symm rfl rfl _

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
