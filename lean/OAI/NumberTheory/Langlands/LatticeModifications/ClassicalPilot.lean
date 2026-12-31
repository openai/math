module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue

/-!
# Framed string as pilot
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG

namespace Tags

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  (π : E ≃ E) (t : P.Panel → Tag p K)

def residualMap :
    (ofTag P π t).Hom (rational p P π (resField K)) where
  base := WittVector.map (unitBall.residue K)
  ambient := Frame.red p K
  square := red_algebraMap_witt
  tag i := Laurent.of_injective (by
    change algebraMap _ _ _ = _
    rw [← red_algebraMap_witt]
    change _ = Laurent.of (p : WittVector p (resField K))
    rw [map_natCast]
    exact congrArg Units.val (t i).red_z)
  perm := rfl
  frobA a := by
    ext i
    exact map_pow _ _ _
  frob := Frame.red_frob

end Tags

namespace Wall

open CategoryTheory

namespace FieldOver

variable {G : Ground} (F : FieldOver G)

lemma res_map (x : unitBall F.K) :
    unitBall.residue F.K (algebraMap G.k _ (F.residue x)) = unitBall.residue F.K x := by
  symm
  rw [← sub_eq_zero, ← map_sub, unitBall.residue_eq_zero]
  exact F.residue_eq.mp rfl


def resEquiv : G.k ≃+* resField F.K :=
  RingEquiv.ofBijective ((unitBall.residue F.K).comp (algebraMap G.k _)) ⟨
    RingHom.injective _,
    by intro y; obtain ⟨x,rfl⟩ := unitBall.residue_surjective F.K y; exact ⟨_,F.res_map x⟩⟩

lemma resEquiv_symm_residue :
    F.resEquiv.symm.toRingHom.comp (unitBall.residue F.K) = F.residue.toRingHom :=
  RingHom.ext fun x => F.resEquiv.symm_apply_eq.mpr (F.res_map x).symm

def residueFrame : F.Frame →+* Laurent G.p G.k :=
  (Laurent.map F.resEquiv.symm.toRingHom).comp (Witt.Frame.red G.p _)

lemma residueFrame_of (x) :
    F.residueFrame (Witt.Frame.of x) = Laurent.map F.residue.toRingHom x := by
  rw [residueFrame, RingHom.comp_apply, Witt.Frame.red_of, ← RingHom.comp_apply,
    ← Laurent.map_comp, F.resEquiv_symm_residue]

lemma residueFrame_gauge (j) :
    Gauge.map F.residueFrame (F.gauge j) = G.ratConst G.home j :=
  calc
    _ = G.ratMap F.red (G.ratConst F.ring j) :=
      congrArg (fun φ => Gauge.map φ (G.ratConst F.ring j))
        (show F.residueFrame.comp Witt.Frame.of = _ from RingHom.ext F.residueFrame_of)
    _ = _ := G.ratMap_ratConst ..

instance : PerfectRing F.ring G.p := by change PerfectRing (unitBall F.K) G.p; infer_instance

end FieldOver


variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

namespace Scene

variable (C : Scene S F)

def residueMap (i) : (C.tags i).Hom (S.rationalTags R.k i) :=
  (Tags.rationalHom _ _ _ F.resEquiv.symm.toRingHom).comp (Tags.residualMap ..)

lemma residueMap_base (i) :
    (C.residueMap i).base = WittVector.map F.residue.toRingHom :=
  congrArg WittVector.map F.resEquiv_symm_residue

lemma residueMap_ambient (i) : (C.residueMap i).ambient = F.residueFrame := rfl

abbrev Cast := (i : R.I) → (S.profile i).Actors (C.tags i).tag

namespace Framed
variable {C} (x : C.Framed)

def act (u : C.Cast) : C.Framed := fun i => (x i).act (u i)

lemma exists_act {x y : C.Framed} (h : x.strings = y.strings) :
    ∃ u, x.act u = y := by
  choose u hu using fun i => Tags.Framed.exists_act Witt.Frame.algebraMap_injective (congrFun h i)
  exact ⟨u,funext hu⟩

def data : S.Matrices F.W := fun i => (x i).data

def residue : S.Score R.k := fun i => (x i).map (C.residueMap i)

lemma residue_data : x.residue.data = Shape.Matrices.map (WittVector.map F.residue.toRingHom) x.data :=
  funext fun i => congrArg (fun φ => Profile.VertexData.map φ (x.data i)) (C.residueMap_base i)

lemma residue_close (i) : x.residue.close i = Gauge.map F.residueFrame (x i).close := rfl


def pilot : Pilot S F where
  data := (S.fullAtlasEquiv F.ring).symm x.data
  badge := Shape.Score.badge (A := R.home) x.residue
  red := by
    apply S.full_bijective.1
    rw [S.full_map]
    change Shape.Matrices.map _ ((S.fullAtlasEquiv F.ring) _) = S.fullAtlasEquiv R.home ((S.fullAtlasEquiv R.home).symm _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact x.residue_data.symm

lemma pilot_full : S.full x.pilot.data = x.data :=
  (S.fullAtlasEquiv F.ring).apply_symm_apply _

lemma pilot_score : x.pilot.badge.score = x.residue :=
  Shape.Score.badge_score _

lemma pilot_g (i) : x.pilot.badge.g i = Gauge.map F.residueFrame (x i).close := rfl

lemma pilot_smul (j : R.JAll) : (j • x).pilot = j • x.pilot := by
  refine Pilot.ext rfl (Badge.ext ?_ (funext fun i => ?_))
  · rw [← Pilot.red, ← Pilot.red]
    rfl
  · rw [pilot_g, Pilot.smul_badge, Badge.smul_g,pilot_g,smul_close,map_mul,
      FieldOver.residueFrame_gauge]

end Framed


abbrev qVal (q : S.inputs F.ring) (i : S.Panel) : unitBall F.K :=
  core.proj R.p _ (q i)

lemma clutch {q : S.inputs F.ring} (h : C.At (qVal q)) :
    S.Clutch q (fun i => (C.tags i).tag) where
  unjet i j := by
    change R.unjet F.ring (R.tag _ _) = (C.tag ⟨i,j⟩).α
    rw [h, Ground.tag]
    simp [qVal]
    rw [Ground.unjet_of,WittVector.map_teichmuller]
    rfl

end Scene

namespace Pilot

open Shape

variable {q : S.inputs F.ring} {a : S.Actor ⊤ F.ring}

def act (p : Pilot S F) (h : a.Fits q) (hq : S.inputs.map F.red q = 0) : Pilot S F where
  data := h.act p.data
  badge := p.badge.act (Actor.map F.red a) (by rw [← hq]; exact h.map _)
  red := by
    rw [h.map_act,p.red,Badge.act_data]
    exact Actor.Fits.act_congr _ hq

end Pilot


open Shape
namespace Scene.Framed

variable {C : Scene S F}
  {q : S.inputs F.ring} (hC : C.At (qVal q)) (hq : S.inputs.map F.red q = 0)

lemma pilot_act (x : C.Framed) {a} (h : Actor.Fits (l := ⊤) a q) :
    (x.act ((clutch C hC).changeActor h)).pilot = x.pilot.act h hq := by
  have ed : (x.act ((clutch C hC).changeActor h)).pilot.data = h.act x.pilot.data := by
    apply S.full_bijective.1
    funext i
    rw [pilot_full,(clutch C hC).full_act,pilot_full]
    rfl
  refine Pilot.ext ed (Badge.ext ?_ (funext fun i => ?_))
  · rw [← Pilot.red,← Pilot.red, ed]; rfl
  · rw [pilot_g]
    change Gauge.map F.residueFrame ((x i).close *
      (Gauge.map _ (Gauge.map (R.unjet F.ring) (a i).2))⁻¹) =
      x.pilot.badge.g i * (Actor.close i (Actor.map F.red a))⁻¹
    rw [map_mul,map_inv,pilot_g,← Actor.map_close]
    apply congrArg (_ * ·⁻¹)
    -- Cancel the final frame in residue using residue on Laurent
    exact congrArg (fun f => Gauge.map f (Gauge.map (R.jetRat F.ring) (a i).2))
      (show F.residueFrame.comp Frame.of = Laurent.map F.residue.toRingHom from
        RingHom.ext F.residueFrame_of)


include hC in
lemma pilot_eq_of_strings {x y : C.Framed} (e : x.strings = y.strings) :
    ∃ a h, x.pilot.act (a := a) h hq = y.pilot := by
  obtain ⟨u,rfl⟩ := exists_act e
  obtain ⟨a,h,rfl⟩ := (clutch C hC).changeActor_surj u
  exact ⟨a,h,(pilot_act hC ..).symm⟩

end Scene.Framed
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
