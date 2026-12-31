module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricSweep
public import OAI.NumberTheory.Langlands.AG.UltraCharted
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol.LyricFee
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Eventually
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-! # Proof of LyricCredit -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open scoped Ultra
open Chart Shape
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
  {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}

open Filter

private lemma uniform {A : Type*} {p : I → A → Prop}
    (h : ∀ a : I → A, ∀ᶠ i in Δ.f, p i (a i)) : ∀ᶠ i in Δ.f, ∀ x, p i x := by
  classical
  cases isEmpty_or_nonempty A
  · exact Eventually.of_forall (fun _ x => isEmptyElim x)
  let a i := Classical.epsilon (fun x => ¬ p i x)
  filter_upwards [h a] with i hi x
  by_contra hn
  exact Classical.epsilon_spec (p := fun x => ¬ p i x) ⟨x,hn⟩ hi

namespace VCharge.Symbol

variable [UltraCharted R.k] {m : VCharge P} (q : Symbol m j) {cr : Y.Crest ct}

private def Check (cr : Y.Crest ct) (x : j.Arc ct U δ) (z : x.Spot) : Prop :=
  q.Clear x z ∧ ∀ d f v, d ∈ b.event r → cr.friend x z d f v →
    ct.recite (RealCoeff.of m.total.div) d f v = q.hint x z + x.Γ.slope q.weights (Berk.pt z)

private lemma check (hq : q.Good U) (s : j.Slide ct Δ U δ)
    (hy : Y.Valid) (hc : cr.Correct P) :
    ∀ᶠ i in Δ.f, q.Check cr (s.x i) (s.z i) := by
  obtain ⟨N⟩ := TwoStage.nonempty F Δ
  refine (q.slide_clear s N hq).and (uniform fun d => uniform fun f => uniform fun v => ?_)
  by_cases e : ∀ᶠ i in Δ.f, d i ∈ b.event r ∧ cr.friend (s.x i) (s.z i) (d i) (f i) (v i)
  · obtain ⟨p,hp⟩ := (UltraCharted.repExact hy.charted Δ F.ball_vClosed).realize
      (fun i => ct.pt (d i) (f i) (v i))
    have done := q.sound s N hq hp (fun i => ct.bare_ne _ _ _)
      (fun g => hc s N g (d := d) (f := f) (v := v) (e.mono fun _ => And.left)
        (e.mono fun _ => And.right) hp)
    filter_upwards [done] with i hi _ _
    rw [ct.recite_of_div,hi]
  · exact (Ultrafilter.eventually_not.mpr e).mono fun _ hn ha hb => (hn ⟨ha,hb⟩).elim

private lemma finish (hy : Y.Valid) (hc : cr.Correct P) (m : VCharge P) :
    Sweep cr j (AG.EPicR.cls m.special) (ct.recite (RealCoeff.of m.total.div)) := by
  intro w hw
  obtain ⟨q,V,le,mem,g⟩ := exists_good m j w hw
  refine ⟨V,le,mem,fun U h _ => eventually_mem_nhdsWithin.mono fun δ hδ => ?_⟩
  obtain ⟨e,he,t⟩ := Slide.eventual hδ fun s => q.check (g U h) s hy hc
  exact ⟨e,he, fun x _ hx _ hd => ⟨q.weights,q.hint x,q.sum (g U h),
    fun p _ => q.harmonic x (fun z => (t x z hx).1) p trivial,
    fun z f v => (t x z hx).2 _ f v hd⟩⟩

end VCharge.Symbol

public theorem lyricCreditProof (R : Roster) [UltraCharted R.k] [LyricFlat R] :
    LyricCredit R where
  credit hy hc _ _ h := credit_of_sweep _ hy (fun _ => VCharge.Symbol.finish hy hc) h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
