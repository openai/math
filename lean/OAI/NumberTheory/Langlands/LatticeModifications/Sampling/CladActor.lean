module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clad
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Blend.BlendActor

/-! # Rotating a clad family by a packed actor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall UFrame Filter _root_.CategoryTheory
open scoped Ultra Pallet

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

attribute [local instance] perfAO
open Shape

lemma dew_blend : Blend U.f (U.ult F.ring ≫ T.vO).hom.toRingHom
    (fun i => (proj F.ring i).hom.toRingHom) where
  surj := T.reduce_surj.comp (fun x => ⟨_, x.cls_rep⟩)
  split := Function.bijective_id
  germ h := congrArg T.vO (U.cls_eq.mpr h)
  family {x} h := by
    have a : IsUnit (U.cls x) := (isUnit_map_iff T.reduce _).mp h
    obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp a
    have eq : U.cls (fun i => x i * y.rep i) = U.cls (fun _ => 1) := by
      change U.cls x * U.cls y.rep = 1
      rw [y.cls_rep,e]
    exact (U.cls_eq.mp eq).mono fun _ q => isUnit_iff_exists_inv.mpr ⟨_,q⟩


def prodTag (ct : Y.Activation r C) : S.inputs (PowAlg I F.ring) :=
  S.inputs.map (family (fun _ => 𝟙 _)) ct.q

structure Twist (ct : Y.Activation r C) (I : Type) where
  a : S.Actor ⊤ (PowAlg I F.ring)
  fit : a.Fits (prodTag ct)

namespace Twist
variable {ct : Y.Activation r C} (p : Twist ct I)

def coarse := Actor.map (U.ult _ ≫ T.vO) p.a
def fine := Actor.map (powerMap F.red) p.a
def part (i) := Actor.map (proj _ i) p.a

lemma tag : S.inputs.map (U.ult _ ≫ T.vO) (prodTag ct) = 0 := by
  rw [prodTag,←S.inputs.map_comp,←Category.assoc]
  rw [←upStd,T.std_vO,S.inputs.map_comp,ct.hq,S.map_input_zero]

lemma exists_twist {a : S.Actor ⊤ T.AO} (h : a.Fits 0) :
    ∃ p : Twist ct I, p.coarse T = a := by
  obtain ⟨b,g,e⟩ := (dew_blend T).actor (prodTag ct) a (tag T ▸ h)
  exact ⟨⟨b,g⟩,e⟩

lemma coarse_fit : (p.coarse T).Fits 0 := tag T ▸ p.fit.map _

lemma part_fit (i) : (p.part i).Fits ct.q := by
  have := p.fit.map (proj _ i)
  rwa [prodTag,← S.inputs.map_comp,family_proj,S.inputs.map_id] at this


lemma fine_fit : p.fine.Fits 0 := by
  have := p.fit.map (powerMap F.red)
  have e : family (fun _ : I => 𝟙 _) ≫ powerMap F.red = F.red ≫ family (fun _ => 𝟙 _) := rfl
  rwa [prodTag,← S.inputs.map_comp,e,S.inputs.map_comp,ct.hq,S.map_input_zero] at this

def act (x : I → C.Framed) (i) :=
  (x i).act ((C.clutch ct.scene).changeActor (p.part_fit i))

lemma pilot (x i) : (p.act x i).pilot = (x i).pilot.act (p.part_fit i) ct.hq :=
  Scene.Framed.pilot_act ct.scene ..

lemma pack (x : I → C.Framed) :
    rawPack (fun i => (p.act x i).pilot.data) =
      p.fit.act (rawPack (fun i => (x i).pilot.data)) := by
  apply raw_ext
  intro i
  rw [rawPack_proj,pilot,p.fit.map_act,rawPack_proj]
  exact Actor.Fits.act_congr _ (by rw [prodTag,← S.inputs.map_comp,family_proj,S.inputs.map_id])

lemma clad {x b} (h : Clad T x b) :
    Clad T (p.act x) (b.act (p.coarse T) (p.coarse_fit T)) where
  data := by
    rw [foam,pack,p.fit.map_act,Badge.act_data,← h.data]
    exact Actor.Fits.act_congr _ (tag T)
  fine := by
    obtain ⟨c,cx,cb⟩ := h.fine
    refine ⟨c.act p.fine p.fine_fit,fun i => ?_,?_⟩
    · rw [Badge.map_act,cx,pilot]
      dsimp only [Pilot.act]
      congr 1
      rw [fine,part,←Actor.map_comp,←Actor.map_comp]; rfl
    rw [Badge.map_act,cb,Badge.map_act]

    congr 1
    rw [fine,coarse,←Actor.map_comp,←Actor.map_comp,ult_lace T]

end Twist
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
