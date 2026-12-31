module

public import OAI.NumberTheory.Langlands.LatticeModifications.TopUp
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Thrust
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Under
import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.WidenPin

/-!
# Through paid stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye

open DG Lab Teller Wall Chord _root_.CategoryTheory Widen

set_option backward.isDefEq.lazyProjDelta false

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {A B : Scene (orthant σ)}
    [CanvasLaw] [CastLaw] [SparkLaw] [PlayLaw]

-- Extract the showcase on the chosen stage, with witness marks backed on both ends.
-- As in Teller.BerthProof.ready.
private lemma platform {b : Berth M D P} {n} (u : b.On n) (c : Seal.Mode)
    (i : A.seed.Map b.B.seeds) :
    ∃ F,
      (b.passbook A i).till.Showcase (b.scene.sec c) F ∧
      Nonempty (((b.scene.gen c).pre i).post F.h ≅ (b.passbook A i).seed) ∧
      ∀ d, ∃ k, u.Strong c d k ∧ k.BacksMap ((b.passbook A i).till.mark d) F := by
  rw [b.passbook_eq A i u.fea]
  have y := (Heart.master b.B.reader.heart).toGood
  let F := b.B.studio.look b.mint P.footing.cone c
  have backs (d) : ∃ k, u.Strong c d k ∧ k.BacksMap ((b.till u.fea).mark d) F := by
    obtain ⟨k,h⟩ := u.exists_strong c d
    exact ⟨k, h, h.square u.studio y (u.spark d)⟩
  refine ⟨F, ⟨Venue.staffed (u.studio.bench c),
    u.bond.healthy.tube_footing, ?_, ?_⟩, ?_, backs⟩
  · change (b.scene.sec c).Leg (Berth.On.home u.fea P.cone)
      P.footing.cone (.id _) (.id _) F 1
    rw [← u.cone]
    exact fun _ hz => (u.studio.passport c y).quotes hz
  · exact fun d => (backs d).imp fun _ => And.right
  · exact ⟨(Graph.Rep.preF i).mapIso (u.studio.look c y).gen.some⟩

variable [Price.InitialAPI] [BookLaw]

private lemma upgrade [Serre.Available.{0}] {x : Bullseye M D P.ι} {m n : x.Copy}
    {j : P.E →+ D} {r : ℝ}
    (h : ∀ c, ((m.bill.scene P.footing.cone).bedplate c).Widens
        ((n.bill.scene P.footing.cone).bedplate c) r) :
    TopUp m n j r := by
  intro A B i t a b c d θ s l l' f g w hs
  have u := f.toOn
  have v := g.toOn
  obtain ⟨F, sf, ef, kf⟩ := platform u c (i.comp t)
  obtain ⟨G, sg, eg, kg⟩ := platform v c t
  have wide := h c
  let z := ((m.dock j).scene.gen c).pre (i.comp t)
  unfold Bedplate.Widens at wide
  generalize hz : ((m.bill.scene P.footing.cone).bedplate c).widen
    ((n.bill.scene P.footing.cone).bedplate c) = ψ
  rw [hz] at wide
  refine Scene.Passbook.width_issue l l' f.pass g.pass hs f.one g.one w P.safe_footing sf
    (G := ψ ≫ G) ?_ ?_ (x := z) ef ?_
  · have bp := wide.passport (u.studio.bench c) (v.studio.bench c)
    exact fun _ hk => by simpa only [mul_one] using!
      (bp.quotes hk).comp (sg.leg hk)
  · intro e
    obtain ⟨a,ha,hf⟩ := kf e
    obtain ⟨b,hb,hg⟩ := kg e
    exact ⟨a,hf,(Playbill.Thrust.wide wide u.studio (v.studio.bench c)
      (v.studio.ready.seated c) ha hb).trans hg⟩
  · exact ((wide.banded.pre (i.comp t)).post G).of_iso
      ((Graph.Rep.preF i).mapIso eg.some)
      (z.postIso (DMap.hComp ψ G).symm)
lemma topUpAPI : TopUpAPI where
  upgrade h := upgrade h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
