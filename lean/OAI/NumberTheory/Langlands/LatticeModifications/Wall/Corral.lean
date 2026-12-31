module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.ShortReady

/-!
# Ordinary compatibility and correctness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S}

/-- Activation on any model; definitionally `play` on a rig. -/
def Ordnance.Active.airplay {A : Ordnance S} {t : unitBall F.K}
    (h : A.Active C t) {M : Model O A.T} {r : Reading A.D O}
    (k : ∀ p d, ∃! x, M.Arrived r t p d x) : M.deck.Activation r C where
  t := t
  pos := h.depth.symm ▸ A.positive
  q := h.q
  hq := h.red_q
  scene := h.at_q
  unique d p _ := by
    obtain ⟨x,hx,u⟩ := k p d
    exact ⟨x,⟨hx,fun i => i.elim⟩,fun _ hy => u _ hy.layer⟩

namespace Deck

variable {Y : Deck O Empty} {W : Setting R} {r : Reading W O}

def still (Y : Deck O Empty) : Y.Drift :=
  prod.snd .. ≫ prod.snd ..

lemma total [ReadingAPI] [MotionAPI] [TubeAPI]
    (ct : Y.Activation r C) : Sampling.Total (Y.still.crest ct) := by
  intro D T b j
  refine (j.short_ready ct).mono ?_
  intro U δ x ready d _ z
  obtain ⟨f,s,a⟩ := ready.collar x.follows z
  exact ⟨f.toFramed, ⟨⟨s,a⟩, fun _ _ => ⟨fun i => i.elim, fun i => i.elim⟩⟩, s⟩

namespace Spar

/-- The spar sees all the flex-lift actions. -/
def Wide {T : Trait S} {M : Model O T} (J : M.deck.Spar)
    {N : Precision S} (s : M.FlexLift N) : Prop :=
  ∀ {A : R.Alg} (x : M.space A) e a h, J.Connects x (s.lift x e a h) a

variable {A : Ordnance S} {t : unitBall F.K}
  (h : A.Active C t) {M : Model O A.T} {r₀ : Reading A.D O}
  (cal : ∀ p d, ∃! x, M.Arrived r₀ t p d x)
  {J : M.deck.Spar} {s : M.FlexLift A.N}

lemma Wide.loft (hw : J.Wide s) :
    M.deck.still.Loft (h.airplay cal) J := by
  rintro B _ _ φ _ x hx ⟨q,a,ha⟩ eq w
  have ht : M.flexBase.app x = R.line.map φ (F.coord t) := by
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).1
    change core.proj R.p B (M.deck.t.app x) =
      (core.map R.p φ ≫ core.proj R.p _) _
    rw [core.map_proj, hx]
    exact congrArg φ (F.proj_coord t).symm
  have he : q = A.T.adjust A.N (M.flexBase.app x) (S.inputs.map φ h.drift) := by
    rw [ht, ← Trait.map_adjust]
    exact eq
  subst q
  obtain ⟨p,ex,ey,ea⟩ := hw x _ _ ha
  refine ⟨p,ex,ea,?_,funext fun i => i.elim⟩
  rw [ey]
  change O.base.app (M.map.app _) = _
  erw [s.over,O.base_lift]
  rfl

lemma Wide.correct [WesterlyLaw] (hw : J.Wide s) (hv : M.deck.Valid) :
    (M.deck.still.crest (h.airplay cal)).Correct J :=
  WesterlyLaw.correct hv (hw.loft h cal)

lemma Wide.compatible (hw : J.Wide s) :
    (Sampling.World.plain C).Compatible (h.airplay cal) J := by
  rintro d _ f v _ v' _ _ a ha rfl
  let x := (h.airplay cal).pt d f v
  have hx : M.Arrived r₀ t f.pilot d x := ((h.airplay cal).arrived d f v).layer
  have hy := Model.Arrived.lift h hx ha s
  have hy' : M.Arrived r₀ t (f.pilot.act ha (h.airplay cal).hq) d
      ((h.airplay cal).pt d (f.act ((C.clutch (h.airplay cal).scene).changeActor ha)) v') := by
    rw [← Scene.Framed.pilot_act (h.airplay cal).scene]
    exact ((h.airplay cal).arrived ..).layer
  rw [← (cal _ _).unique hy hy']
  exact hw ..

end Spar
end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
