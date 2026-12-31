module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Compatible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-! # Reframe by a high shift -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

open Shape Scene

lemma high_low {n : ℕ} {E : Type} (l : ℕ) (x : Gauge n E (R.Jet ⊤ F.ring))
    (h : Gauge.Congr (F.level l) (Gauge.map (R.unjet _) x) 1) :
    Gauge.map (JetRing.lower (le_top : (l : ℕ∞) ≤ _)) x = 1 := by
  let b := JetRing.lower (le_top : (l : ℕ∞) ≤ _) (p := R.p)
    (R := R.Coord F.ring)
  let f := b.comp (jetInv F.ring)
  have le : F.level l ≤ Ideal.comap f ⊥ := by
    rw [FieldOver.level,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,Ideal.mem_bot]
    rw [map_pow,map_natCast]
    exact JetRing.pow_eq_zero _
  have g := Gauge.congr_bot.mp (h.map f le)
  rw [map_one] at g
  have e : f.comp (R.unjet F.ring) = b := by unfold f; rw [RingHom.comp_assoc,jetInv_unjet]; rfl
  change Gauge.map b x = 1
  rw [←e]; exact g


lemma high_actor {l : ℕ} {x y : C.Tune F.osc} (h : x.HighShift y l)
    {q} (hq : C.At (qVal q)) :
    ∃ a : S.Actor ⊤ F.ring, ∃ g, x.toFramed.act ((C.clutch hq).changeActor (a := a) g) =
      y.toFramed ∧ Actor.lower (le_top : (l : ℕ∞) ≤ _) a = 1 := by
  choose a e using h.actor
  let c := C.clutch hq
  obtain ⟨b,g,rfl⟩ := c.changeActor_surj a
  refine ⟨b,g,funext fun i => Tags.Framed.ext (e i).1.symm
    (mul_right_cancel ((Tags.Framed.close_act ..).trans (e i).2.1.symm)),?_⟩
  funext i
  exact Prod.ext (funext fun j => Prod.ext
    (high_low (F := F) _ (((b i).1 j).1) ((e i).2.2.2 j).1)
    (high_low (F := F) _ (((b i).1 j).2) ((e i).2.2.2 j).2))
      (high_low (F := F) _ (b i).2 (e i).2.2.1)


lemma high_reframe {P : Y.Spar} (hw : W.Valid) (hc : W.Compatible ct P)
    {x y : C.Tune F.osc} (h : x.HighShift y O.level) {w a} (f : W.has x.toFramed w a)
    (ℓ : D.Stone) :
    ∃ v, W.has y.toFramed v a ∧ P.Connects (ct.pt ℓ x.toFramed w) (ct.pt ℓ y.toFramed v) 1 := by
  obtain ⟨v,g⟩ := hw.reframe f y.toFramed h.strings
  obtain ⟨a,t,e,b⟩ := high_actor h ct.scene
  exact ⟨v,g,b ▸ hc ℓ f g t e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
