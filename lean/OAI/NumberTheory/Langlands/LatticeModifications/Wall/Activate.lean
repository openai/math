module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving

/-!
# Activation of a deck from an active ordnance
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Shape

namespace FieldOver

variable {G : Ground} (F : FieldOver G) (t : unitBall F.K)

def coord : G.Coord F.ring := (inv (core.proj G.p F.ring)) (t : F.ring)

lemma proj_coord : core.proj G.p F.ring (F.coord t) = (t : F.ring) :=
  ConcreteCategory.congr_hom (IsIso.inv_hom_id (core.proj _ _)) _

lemma red_coord (ht : ‖t‖ < 1) :
    G.line.map F.red (F.coord t) = (0 : G.Coord G.home) := by
  apply (ConcreteCategory.bijective_of_isIso (core.proj G.p G.home)).injective
  rw [show core.proj G.p G.home (0 : G.Coord G.home) = 0 from map_zero (core.proj _ _).hom]
  have := ConcreteCategory.congr_hom (core.map_proj G.p F.red) (F.coord t)
  simp only [ConcreteCategory.comp_apply,F.proj_coord] at this
  apply this.trans
  exact F.residue_eq.mpr (by simpa)

end FieldOver

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Ordnance S}
  {C : Scene S F} {t : unitBall F.K}

namespace Ordnance.Active
variable (h : A.Active C t)

def drift : S.inputs F.ring :=
  fun i => F.coord (h.compatible.choose i)

def q : S.inputs F.ring :=
  A.T.adjust A.N (F.coord t) h.drift


lemma red_q : S.inputs.map F.red h.q = 0 := by
  rw [q,Trait.map_adjust,F.red_coord t h.small,Trait.adjust_at_zero]

lemma at_q : C.At (Scene.qVal h.q) := by
  convert h.compatible.choose_spec
  funext i
  change (core.proj R.p F.ring).hom
      (A.T.eval (F.coord t) i + Precision.power (F.coord t) (A.N i) *
        F.coord (h.compatible.choose i)) =
    A.T.eval (t : F.ring) i + Precision.power t (A.N i) * h.compatible.choose i
  rw [map_add,map_mul,A.T.map_eval]
  erw [F.proj_coord,F.proj_coord]
  cases A.N i with
  | none => rw [Precision.power,map_zero]; rfl
  | some a => rw [Precision.power,map_pow]; erw [F.proj_coord]; rfl


def play (X : A.Rig) (k : X.M.Calibrated X.r t C) :
    X.M.deck.Activation X.r C where
  t := t
  pos := k.pos
  q := h.q
  hq := h.red_q
  scene := h.at_q
  unique d p _ := by
    obtain ⟨x,hx,u⟩ := k.unique p d
    exact ⟨x,⟨hx,fun i => i.elim⟩,fun _ hy => u _ hy.layer⟩


end Ordnance.Active

namespace Model

variable {O : Layer S} {p : Pilot S F} {D : Setting R} {d : D.Stone} {r : Reading D O}

lemma Arrived.flexBase {T : Trait S} {M : Model O T} {x} (hx : M.Arrived r t p d x) :
    M.flexBase.app x = F.coord t :=
  (ConcreteCategory.bijective_of_isIso (core.proj R.p F.ring)).injective
    (hx.param.trans (F.proj_coord t).symm)

lemma Arrived.lift {M : Model O A.T} (h : A.Active C t)
    {x} (hx : M.Arrived r t p d x) {a : S.Actor ⊤ F.ring} (ha : a.Fits h.q)
    (s : M.FlexLift A.N) :
    M.Arrived r t (p.act ha h.red_q) d
      (s.lift x h.drift (Actor.lower le_top a) (by rw [hx.flexBase]; exact ha.lower _)) := by
  rw [Arrived,s.over]
  have e : A.T.adjust A.N (M.flexBase.app x) h.drift = h.q := by
    rw [hx.flexBase]; rfl
  have hb : Allowed (O.t.app (M.map.app x)) h.q := by
    rw [← e]
    exact A.T.allowed_adjust _ _ _
  convert Reading.Arrived.lift hx ha h.red_q hb using 1
  exact O.lift_congr e rfl rfl

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
