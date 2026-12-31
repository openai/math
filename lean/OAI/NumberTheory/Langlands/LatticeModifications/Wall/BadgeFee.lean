module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Slack.Basket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Skill

/-!
# Collecting vertical fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Crewed

lemma FieldOver.refund {G : Ground} (F : FieldOver G)
    {X : Space G.k} {g : GD X} {t : Parameter g} {d : ℝ} (hd : 0 < d)
    {x : X F.ring} (hx : t.val x ≠ 0) (L : VLine t) :
    d * L.height (F.valEnv hd) x hx = L.height (F.valEnv zero_lt_one) x hx := by
  unfold VLine.height
  apply show ∀ y : ℝ, d * (y / d) = y / 1 from fun _ =>
    (mul_div_cancel₀ _ hd.ne').trans (div_one _).symm

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {A : Ordnance S} {C : Scene S F} {t : unitBall F.K}

namespace Ordnance.Active

variable (h : A.Active C t) (X : A.Rig) (cal : X.M.Calibrated X.r t C)

lemma fee_div (L : VLine X.farm.param) (d f v) (hx) :
    X.fee C t (RealCoeff.of L.div) d f v =
      L.height (F.valEnv zero_lt_one) ((h.play X cal).pt d f v) hx := by
  have hx' : X.M.Arrived X.r t f.pilot d _ := ((h.play X cal).arrived d f v).layer
  change X.M.read X.r t f.strings d _ = _
  rw [cal.read_spec f hx', LinearMap.smul_apply, Parameter.Touch.eval_of]
  exact F.refund cal.pos _ _

variable [AirAPI S] [ClimateAPI S] [LinkAPI R.toGround] [LandAPI S] [ChartedAPI R.k]
  {m : ℕ} (s : X.M.Slack A.N m)

include cal h in
lemma contributes (d) :
    (s.step.basket X.nice.toValid).Contributes (h.play X cal) (X.farm.cl d) (X.fee C t d) := by
  induction d using RealCoeff.inductionOn with
  | add _ _ ih ik =>
    rw [map_add,map_add]
    exact .add ih ik
  | smul _ _ ih =>
    rw [map_smul,map_smul]
    exact .smul _ ih
  | of' d =>
    obtain ⟨L,rfl⟩ := Quotient.exists_rep d
    change Deck.Spar.Contributes _ (h.play X cal) (X.farm.cl (RealCoeff.of L.div))
      (X.fee C t (RealCoeff.of L.div))
    obtain ⟨c,b,u⟩ := s.padded X.nice L
    let v : Deck.VCharge (s.step.basket X.nice.toValid) := {
      total := L.pull (GD.fromDiscrete _ (𝟙 _)) (fun _ _ h => h)
      special := L.line.pull X.farm.gdSp
      iso := Iso.refl _
      carry := c
      frame := b
      agree := by
        intro B w x y hx hy e v
        have e' := e.push X.farm.gdSp
        erw [u w x hx ⟨e'.src.trans hx.symm,e'.tgt.trans hy.symm⟩]
        exact L.line.sheaf.map_act _ _ e' _ _ (Space.map_id ..) _
    }
    have : X.fee C t (RealCoeff.of L.div) =
        (h.play X cal).recite (RealCoeff.of v.total.div) := by
      funext d f w
      rw [Deck.Activation.recite_of_div]
      exact h.fee_div X cal L d f w ((h.play X cal).bare_ne d f w)
    have ee : X.farm.cl (RealCoeff.of L.div) = EPicR.cls v.special := by
      rw [Farm.cl, LinearMap.comp_apply,VDivR.cls_of]
      exact EPicR.pull_cls _ L.line
    rw [ee,this]
    exact .charge v

open Sampling

lemma empowers [WesterlyLaw] [ReadingAPI] [MotionAPI] [TubeAPI]
    (valid : X.M.deck.Valid) (law : License R)
    (cert : ∀ {crest : X.M.deck.Crest (h.play X cal)} {P}, crest.Correct P →
      (∀ α V, X.fees C t α V → P.Contributes (h.play X cal) α V) →
      law.Certifies crest P (X.fees C t)) :
    law.skill.Empowers (h.play X cal) (X.fees C t) := by
  obtain ⟨m,⟨s⟩⟩ := X.loose
  have hw : Deck.Spar.Wide _ _ := s.step.wide X.nice.toValid
  refine ⟨_,_, cert (hw.correct h cal.unique valid) ?_, Deck.total _, hw.compatible h cal.unique⟩
  rintro _ _ ⟨d,rfl,rfl⟩
  exact h.contributes X cal s d

include h cal in
lemma legible [Deck.LyricFlat R] (valid : X.M.deck.Valid) (s d) :
    C.Legible (fun x => X.M.read X.r t x s d) := by
  intro B _ _ _ _ _ _ x
  obtain ⟨m,⟨l⟩⟩ := X.loose
  exact ((h.contributes X cal l d).smooth valid s x 0).1

end Ordnance.Active
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
