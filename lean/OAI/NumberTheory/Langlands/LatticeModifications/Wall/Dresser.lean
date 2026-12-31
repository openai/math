module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRibbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MerActor

/-!
# Acting on arc data with a truncated actor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Shape

/-- A dresser is just a fitted actor with the inputs remembered. -/
abbrev Shape.dresser {R : Roster} (S : Shape R) (l : ℕ∞) :=
  Reframe.arrows l (𝟙 S.inputs)

def FieldOver.admitBar {G : Ground} (F : FieldOver G) : F.ring ⟶ F.osc.bar :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom G.k (unitBall F.K) F.K)

namespace Scene
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

lemma MerTune.raw_at_full {Q : Osc F} (x : C.MerTune Q) :
    S.full x.raw = Matrices.map Witt.WB.witt x.data :=
  (S.fullAtlasEquiv Q.bar).apply_symm_apply _

lemma MerTune.raw_under_map {Q Q' : Osc F} (x : C.MerTune Q) (f : Q.Hom Q') :
    (x.map f).raw = (S.atlas ⊤).map f.bar x.raw := by
  apply S.full_bijective.1
  rw [raw_at_full, S.full_map, raw_at_full, data_map, ← Matrices.map_comp, ← Matrices.map_comp]
  congr 2
  exact RingHom.ext fun _ => Witt.WB.witt_map ..

lemma Framed.raw_mer_bar (x : C.Framed) :
    (Tune.ofFramed x).mer.raw = (S.atlas ⊤).map F.admitBar x.pilot.data := by
  apply S.full_bijective.1
  rw [MerTune.raw_at_full, S.full_map, x.pilot_full, Tune.data_mer, ← Matrices.map_comp]
  exact congrArg (fun f => Matrices.map f x.data)
    (show Witt.WB.witt.comp Witt.WB.of = WittVector.map F.admitBar.hom.toRingHom from
      RingHom.ext fun _ => Witt.WB.witt_of _)

end Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

namespace Shape
variable (R F)

/-- Jet at infinite level associated to bounded Witt vector. -/
def castWB : F.osc.WB →+* R.Jet ⊤ F.osc.bar :=
  (jetInv (R := R) F.osc.bar).comp Witt.WB.witt

lemma unjet_castWB (v) : R.unjet _ (castWB R F v) = v.witt :=
  DFunLike.congr_fun (unjet_jetInv (R := R) (A := F.osc.bar)) (Witt.WB.witt v)

lemma twist_castWB (g : Gauge R.n R.E F.osc.WB) :
    Gauge.map (castWB R F) (Gauge.shiftMap R.σ Witt.WB.frob.toRingHom g) =
    twist R ⊤ _ (Gauge.map (castWB R F) g) := by
  have h : (castWB R F).comp Witt.WB.frob.toRingHom =
      (R.twist ⊤ _).comp (castWB R F) := by
    ext v : 1
    apply (unjet_bijective (A := F.osc.bar)).1
    rw [RingHom.comp_apply, unjet_castWB, RingHom.comp_apply, R.unjet_twist, unjet_castWB]
    exact Witt.WB.witt_frob v
  exact congrArg (fun f => Gauge.shiftMap R.σ f g) h

variable {R F}

def changeWB (l : ℕ∞) (a : S.Changes F.osc.WB) : S.Actor l F.osc.bar :=
  Actor.lower le_top (Changes.map (castWB R F) a)

end Shape

namespace Scene.MerTune

variable {q : S.inputs F.ring}

private lemma tag (h : C.At (Scene.qVal q)) (i : S.Panel) :
    castWB R F ((C.merTags F.osc i.1).tag i.2) =
      S.tags ⊤ (S.inputs.map F.admitBar q) i := by
  have t : (C.merTags F.osc i.1).tag i.2 = Witt.WB.of ((C.tags i.1).tag i.2) := rfl
  have m : R.jetMap ⊤ F.admitBar (S.tags ⊤ q i) =
      S.tags ⊤ (S.inputs.map F.admitBar q) i :=
    R.map_tag ⊤ F.admitBar _
  apply (unjet_bijective (A := F.osc.bar)).1
  rw [← m, unjet_castWB, t, Witt.WB.witt_of, ← R.map_unjet]
  rw [show R.unjet _ (S.tags ⊤ q i) = _ from (C.clutch h).unjet i.1 i.2]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma raw_castWB (x : C.MerTune F.osc) :
    Matrices.map (castWB R F) x.data = x.raw := by
  apply S.full_bijective.1
  rw [raw_at_full, full, ← Matrices.map_comp]
  congr 2
  exact RingHom.ext fun _ => unjet_castWB ..

variable {x y : C.MerTune F.osc} {a : S.Changes F.osc.WB}

/-- A full change of MerTune gives an honest change of frames at each actor level. -/
lemma Transfer.raw_act (h : x.Transfer y a) (hq : C.At (Scene.qVal q)) (l : ℕ∞) :
    ∃ h : (changeWB l a).Fits (S.inputs.map F.admitBar q),
      h.act ((S.forget le_top).app x.raw) = (S.forget le_top).app y.raw := by
  have d : h.fit.act (Gauge.shiftMap R.σ Witt.WB.frob.toRingHom) x.data = y.data := by
    funext i
    exact congrArg Tags.Framed.data (h.act i)
  have ha : Actor.Fits (Changes.map (castWB R F) a) (S.inputs.map F.admitBar q) :=
    h.fit.map _ (tag hq)
  unfold changeWB
  refine ⟨ha.lower le_top, ?_⟩
  rw [← ha.forget_act]
  apply congrArg
  have m := h.fit.map_act _ x.data (castWB R F) (tag hq) _ (twist_castWB R F)
  rw [d, raw_castWB, raw_castWB] at m
  exact m.symm

end Scene.MerTune

namespace Deck.Chart.Arc

open AlgebraicGeometry.Langlands

variable {O : Layer S} {σ : Type} {Y : Deck O σ}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} {b : BG Y.special D T} {j : Y.Chart b}
  {W : Setting R} {r : Reading W O} {ct : Y.Activation r C} {U : Finset D.Places} {δ : ℝ}

variable (x : j.Arc ct U δ) (z : x.Spot)

lemma raw_at_spot :
    O.base.app (Y.map.app (x.spot z)) =
      (S.forget le_top).app (x.path.evalTune z).raw := by
  rw [spot, point, Y.map.naturality, O.base.naturality, x.raw, ← (S.forget _).naturality]
  exact congrArg _ (x.path.tune.raw_under_map (F.eval z)).symm

end Deck.Chart.Arc

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
