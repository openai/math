module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly
public import OAI.NumberTheory.Langlands.AG.UltraCharted
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Corral
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.OnShort.Short
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Slide.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Eventually
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Slack.Basket
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-!
# Tracking reductions on sweeps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space Shape Filter
open scoped Ultra

namespace Deck.Chart

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C}
  {P : Y.Spar} {c : Y.Drift}
  {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}

private def tracks (cr : Y.Crest ct) (x : j.Arc ct U δ) (z : x.Spot) : Prop :=
  ∀ d f v, d ∈ b.event r → cr.friend x z d f v →
    ct.root d f v = b.center (x.Γ.branch z).w

variable [UltraCharted R.k] [SeamLaw] (hy : Y.Valid)
  (hc : (c.crest ct).Correct P)

include hy hc

omit hy hc [UltraCharted R.k] [SeamLaw] in
private lemma unif {A : Type*} {p : I → A → Prop}
    (h : ∀ a : I → A, ∀ᶠ i in Δ.f, p i (a i)) : ∀ᶠ i in Δ.f, ∀ x, p i x := by
  cases isEmpty_or_nonempty A
  · exact Eventually.of_forall (fun _ x => isEmptyElim x)
  filter_upwards [h (fun i => Classical.epsilon fun x => ¬ p i x)] with i hi x
  exact of_not_not fun hn => Classical.epsilon_spec (p := fun x => ¬ p i x) ⟨x,hn⟩ hi

private lemma Slide.tracking (s : j.Slide ct Δ U δ) :
    ∀ᶠ i in Δ.f, tracks (c.crest ct) (s.x i) (s.z i) := by
  obtain ⟨N⟩ := TwoStage.nonempty F Δ
  obtain ⟨g⟩ := s.route
  refine unif fun d => unif fun f => unif fun v => ?_
  by_cases e : ∀ᶠ i in Δ.f, d i ∈ b.event r ∧
    (c.crest ct).friend (s.x i) (s.z i) (d i) (f i) (v i)
  swap
  · exact (Ultrafilter.eventually_not.mpr e).mono fun _ hn ha hb => (hn ⟨ha,hb⟩).elim
  obtain ⟨p,rp⟩ := (hy.charted.repExact Δ F.ball_vClosed).realize
    (fun i => ct.pt (d i) (f i) (v i))
  have t := hc s N g (d := d) (f := f) (v := v)
    (e.mono fun _ => And.left) (e.mono fun _ => And.right) rp
  have vk : VClosed R.home := VClosed.field R.k
  have residue := ((hy.charted.repExact Δ vk).eq_iff
    (rp.map F.red) (g.residue.app Y.spIncl)).mp (by
      have eo : N.vO ≫ N.oL = Δ.upMap F.red := by ext; exact N.residue_reduce _
      rw [←eo, Y.space.map_comp, t.special, ← Y.spIncl.naturality,
        show (g.fore.map N.vO).pt = Y.special.space.map N.vO g.fore.pt from rfl,
        Y.special.space.map_comp])
  obtain ⟨a,A,seam,-⟩ := SeamLaw.seamed s N g f (e.mono fun i hi => hi.2.1)
  filter_upwards [residue,seam] with i r b _ _
  exact RootPt.ext b.2 (Y.spIncl_injective ((ct.red ..).symm.trans r))

lemma short_tracks : j.OnShort ct fun x =>
    ∀ z d f v, d ∈ b.event r → (c.crest ct).friend x z d f v →
      ct.root d f v = b.center (x.Γ.branch z).w := by
  intro w hw
  refine ⟨_, Finset.Subset.refl T, hw,
    fun U _ _ => eventually_mem_nhdsWithin.mono fun δ hδ => ?_⟩
  obtain ⟨e,he,t⟩ := Slide.eventual (j := j) (U := U) hδ fun s => s.tracking hy hc
  exact ⟨e,he,fun x _ hx z => t x z hx⟩

end Deck.Chart

namespace Model

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
  {F : FieldOver R.toGround} {C : Scene S F} {M : Model O T}
  {D : Setting R} {r : Reading D O} {ct : M.deck.Activation r C}

private lemma ct_ext (x y : M.deck.Activation r C) (e : x.t = y.t) : x = y := by
  have eq : x.q = y.q := by
    funext i
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p F.ring)).1
    have e := sub_right_inj.mp ((x.scene i).symm.trans (y.scene i))
    simpa using congrArg (fun w => w.coeff 0) e
  cases x; cases y; cases e; cases eq; rfl

private lemma director (D : Setting R)
    {t : unitBall F.K} (hp : 0 < -Real.log ‖t‖)
    (ht : ∃ e, C.At (T.offset N t e)) :
    (Ordnance.mk D T N 0 _ hp).Active C t := by
  have ne : t ≠ 0 := by rintro rfl; simp at hp
  exact ⟨ne, (Real.log_neg_iff (norm_pos_iff.mpr ne)).mp (neg_pos.mp hp), rfl, ht⟩

variable [PlateauAPI R]

lemma offerActivation_api (ok : M.Valid)
    {t : unitBall F.K} (hp : 0 < -Real.log ‖t‖)
    (ht : ∃ e, C.At (T.offset N t e)) (r : Reading D O) :
    ∃ ct : M.deck.Activation r C, ct.t = t :=
  ⟨(director D hp ht).airplay (ok.arrives r hp), rfl⟩

variable [WesterlyLaw] [LandAPI S] [ReadingAPI] [MotionAPI] [TubeAPI]

lemma modeling_api (ok : M.Valid) (loose : M.Loose N) :
    ∃ P : M.deck.Spar, M.deck.Valid ∧
      ∀ {D : Setting R} {r : Reading D O}
        {F : FieldOver R.toGround} {C : Scene S F} (ct : M.deck.Activation r C),
        (∃ e, C.At (T.offset N ct.t e)) →
        (Sampling.World.plain C).Compatible ct P ∧
        (M.deck.still.crest ct).Correct P ∧ Sampling.Total (M.deck.still.crest ct) := by
  obtain ⟨_,⟨s⟩⟩ := loose
  have wide : Deck.Spar.Wide _ _ := s.wide ok
  have valid := PlateauAPI.deck ok
  refine ⟨s.basket ok,valid,?_⟩
  intro D r F C ct ht
  have cal := ok.arrives r ct.pos
  have h := director D ct.pos ht
  rw [ct_ext ct (h.airplay cal) rfl]
  exact ⟨wide.compatible h cal, wide.correct h cal valid, Deck.total _⟩

variable [HarborAPI] [UltraCharted R.k] [SeamLaw]

lemma chinook_api (ok : M.Valid) (loose : M.Loose N)
    (tuned : ∃ e, C.At (T.offset N ct.t e))
    {K : CFF.FunctionField R.k} {L : Finset K.Places}
    {bg : BG M.deck.special K L} (j : M.deck.Chart bg) :
    j.OnShort ct fun a =>
      (∃ b N, a.path.Harbor b N) ∧
      ∀ d ∈ bg.event r, ∀ z, ∃ f : C.Framed,
        f.strings = a.path.strings z ∧ ct.root d f 0 = bg.center (a.Γ.branch z).w := by
  obtain ⟨P,valid,h⟩ := modeling_api ok loose
  obtain ⟨-,cor,tot⟩ := h ct tuned
  have track := Deck.Chart.short_tracks (j := j) valid cor
  refine (((j.short_harbor ct one_pos).and track).and (tot j)).mono ?_
  rintro U δ a ⟨⟨harbor,sound⟩,mates⟩
  refine ⟨⟨_,harbor⟩,fun d hd z => ?_⟩
  obtain ⟨f,hf,sf⟩ := mates hd z
  exact ⟨_,sf,sound z d f _ hd hf⟩

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
