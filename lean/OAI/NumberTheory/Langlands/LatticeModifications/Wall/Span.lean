module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlood
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare

/-!
# Output of the lower amber lemmas, abstracted from chamber recipe implementation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance Dais Shape Lamp Mint

variable {R : Roster} {S : Shape R} {c : S.Center}
    [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R] [Orientation R.k]
    [Good (Space.pt R.k)] [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {σ : Type} [Finite σ]

namespace Brocade

def ReadySong (m : Brocade S) (A : Ordnance S) (d : Dial S σ) (s : m.Seal A.D) (n : ℕ+)
    (u : S.Panel → σ → ℝ) (p : Regalia S.Panel)
    (f : (U : Set A.D.Stone) → (A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small) →
      (A.alcove d).Stamp → ℂ) :=
  ∀ U, A.D.Coin U → ∀ hs,
    m.Song s n u U p True 1 (Ordnance.raw (f U hs))

def SoloPrice (m : Brocade S) (A : Ordnance S) (d : Dial S σ) (s : m.Seal A.D) (n : ℕ+)
    (u : S.Panel → σ → ℝ) (p : Regalia S.Panel)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (z : Corr R.p R.k [] (S.profile i).word) :=
  m.ReadySong A d s n u p (fun _ hs μ => WTProgram.run A d i j e μ
    (MarkCH.act A.D.wtRep z (MarkCH.std A.D.wtRep (A.D.plaques.chip hs))))

end Brocade

variable [MarkProper R.p R.k R.n R.E]

namespace Shape.Center.Chronicle

variable (K : c.Chronicle)
    (witness : ∀ {a}, R.Seal a → S.Scroll c.i a → c.TintPoly → Prop)
    (order : c.TintPoly → S.Scroll c.i 0)
    (A : Ordnance S) (d : Dial S σ)

/-- One offer specialized by colors (or the residual no-win color) and at all depths. -/
structure SpanVoice {a} (ξ : S.Scroll c.i a) (i : ℕ) (e : c.Garnish)
    (w : A.Offer σ) : Prop where
  honors : WTProgram.Honors A d c.i (i + ∑ t, e t) e ξ w
  issued : w.Issued (i + ∑ t, e t)
  fine : AfterFine A.D w.CanTest
  framed : R.Framed a w.U w.O
  territory (δ) {b} : A.D.plaques.Coin w.U w.O b →
    ∀ z : Option (R.Seal a), A.D.Coin (A.D.territory δ b z)
  sings {n} {L : c.Latch A.T n} : Bazaar K L → L.Glimpse @witness order →
    ∀ {u}, d.Lifts u →
    ∀ {p : c.TintPoly}, p.IsHomogeneous i →
    ∀ {z : Option (R.Seal a)}, z.elim (p = 0) (fun z => witness z ξ p) →
    ∀ δ {b}, A.D.plaques.Coin w.U w.O b →
      K.market.Song () n u (A.D.territory δ b z) (c.train p e) False 1 ((w.leaf δ b).verse d)

structure Spans : Prop where
  creates {n} {L : c.Latch A.T n} :
    Bazaar K L → L.Glimpse @witness order →
    ∀ {u}, d.Lifts u →
    ∀ {p : c.TintPoly} {e : c.Garnish} {j},
      (p = 0 ∨ ∃ i : ℕ, p.IsHomogeneous i ∧ j = c.a.dim + i + ∑ t, e t) →
      (∀ U, A.D.Coin U → ∃ f : A.Verse d, K.market.Song () n u U (c.cape p e) True 1 f) ∧
      ∀ z, bounded.act z (Postmark.std R.p R.k R.n R.σ 0).atom = order p →
        K.market.SoloPrice A d () n u (c.cape p e) c.i j e z
  voices {a} {ξ : S.Scroll c.i a} {i : ℕ} :
    ξ.HasDegree ((i : ℤ) - wordDim c.profile.word) → ∀ e,
      ∃ w, K.SpanVoice (@witness) order A d ξ i e w

end Shape.Center.Chronicle

variable {A : Ordnance S} {d : Dial S σ} [ChowCharge R.k]

namespace Ordnance.Dais

def Willing (H : A.Dais d) :=
  ∀ i j e a (ξ : S.Scroll i a) (w : H.Hatch i j e ξ),
    WTProgram.Honors A d i j e ξ w.offer

theorem Willing.spans
    [R.Valid] [Subsingleton R.I] [HomeAPI R] [ReelWarm R] [ReelLegible R]
    [CrownAPI S] [S.RoadAPI] [PostmarkAPI R.p R.k R.n R.E]
    [GD.FloorAPI R.k] [MarketAPI.{1} R] [CarryAPI R.toGround]
    [ReportAPI.{1} R] [ProperCancel (Space R.k)]
    {H : A.Dais d} (h : H.Willing) (portrait : A.D.Portrait)
    (K : c.Chronicle) (witness : ∀ {a}, R.Seal a → S.Scroll c.i a → c.TintPoly → Prop)
    (order : c.TintPoly → S.Scroll c.i 0) :
    K.Spans (@witness) order A d where
  creates := by
    intro n L m gl u lift p e j deg
    obtain ⟨w⟩ := H.hatch c.i j e (order p)
    let o : R.Seal 0 := Postmark.std ..
    have t := H.tint_maker lift gl deg o
    constructor
    · intro U coin
      obtain ⟨b,dab,rfl⟩ := coin.dab portrait c.i w.year.1.t o
      exact ⟨_,w.song m portrait dab (z:=some o) coin t⟩
    · intro z ez U coin hs
      apply Brocade.Solo.issue (w:=w.offer) _ coin hs
      refine ⟨by rw [ez]; exact h _ _ _ _ _ w,
        (Ground.band_zero R.toGround).subset,
        Setting.device_box,R.border_zero,?_⟩
      intro b hb
      have cb := Setting.territory_coin c.i 0 hb.small (some o)
      exact (w.song m portrait (Setting.dab hb) cb t).raw (fun _ _ => rfl)
  voices := by
    intro a ξ i degree e
    obtain ⟨w⟩ := H.hatch c.i (i + ∑ t, e t) e ξ
    have hh := h _ _ _ _ _ w
    have fine : AfterFine A.D w.offer.CanTest :=
      ⟨inferInstance, portrait, w.offer.U, hh.1.co.isOpen.mem_nhds (one_mem _),
        R.border a,R.compact_border a,
        fun _ hj k => (hj k).2,
        fun _ _ sub _ coin => ⟨sub,coin⟩⟩
    refine ⟨w.offer,hh,w.recipe.issued,fine,R.framed_keystone w.frame,
      fun δ _ hb => Setting.territory_coin c.i δ hb.small,?_⟩
    intro n L m gl u lift p hom z wp δ b hb
    exact w.song m portrait (Setting.dab hb) (Setting.territory_coin c.i δ hb.small z)
      (H.tint_train lift gl degree e hom wp)

end Ordnance.Dais
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance Shape

variable {R : Roster} {S : Shape R} {c : S.Center} {n : ℕ+}
    [ChowBM R.k] [Biv (Space R.k)] [Good (Space.pt R.k)] [MarkActionLaws R.p R.k R.n R.E]
    [WTProgram R]
    {σ : Type} [Finite σ] {A : Ordnance S} {d : Dial S σ} {u : S.Panel → σ → ℝ}

namespace Brocade

def Flow (m : Brocade S) (A : Ordnance S) (d : Dial S σ) (s : m.Seal A.D) (n : ℕ+)
    (u : S.Panel → σ → ℝ) (p : Regalia S.Panel)
    (i : R.I) (j : ℕ)
    (z : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) :=
  m.ReadySong A d s n u p (fun _ hs μ =>
    ∑ e ∈ Finset.Iic (S.profile i).dim, WTProgram.run A d i j e μ
      (MarkCH.act A.D.wtRep (z e) (MarkCH.std A.D.wtRep (A.D.plaques.chip hs))))

variable {m : Brocade S} {s : m.Seal A.D} {p : Regalia S.Panel} {i : R.I} {j : ℕ}
    {z : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}

omit [ChowBM R.k] [Biv (Space R.k)] [Good (Space.pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E] [WTProgram R] in
lemma Song.awards {U} {f}
    (h : m.Song s n u U p True 1 (Ordnance.raw (A:=A) (d:=d) f)) :
    Filter.Eventually (fun X : A.Rig => ∃ v w t,
      let g : A.Award d := ⟨X,v,w,t⟩
      g.Valid n ∧ g.Star p u ∧ m.Prices s n U g.X g.fee ∧
      ∀ μ, (A.alcove d).Trusted μ → g.inspect μ = f μ) Filter.atTop := by
  filter_upwards [h] with X ⟨v,w,t,h1,h2,h3,h4⟩
  exact ⟨v,w,t,h1,Award.star_iff.mpr h2,h3,h4.read⟩

lemma issues_of_flow (h : ∀ u, d.Lifts u → m.Flow A d s n u p i j z) :
    m.Issues A d s j p i z n := by
  intro u lift U coin hs
  exact (h u lift U coin hs).awards

lemma Sponsor.flow (sp : m.Sponsor A d s n) (tr : m.Trade A s n)
    (b : A.Body) (dv : d.Valid)
    (q : ((S.profile i).Aux → ℕ) → Regalia S.Panel)
    (sum : p.poly = ∑ e ∈ Finset.Iic (S.profile i).dim, (q e).poly)
    (h : ∀ e, e ≤ (S.profile i).dim →
      (q e).Homog j ∧ m.SoloPrice A d s n u (q e) i j e (z e)) :
    m.Flow A d s n u p i j z := by
  intro U coin hs
  exact sp.sum tr b dv coin _ q _ sum (fun _ g => (h _ (Finset.mem_Iic.mp g)).1)
    (fun _ g => (h _ (Finset.mem_Iic.mp g)).2 U coin hs)

lemma Flow.join {g} (h : m.Flow A d s n u (p.weave g) i j z)
    (tr : m.Trade A s n)
    (folded : m.Folded A d s n p u)
    {k : Brocade S} {t : k.Seal A.D} {B}
    (inset : k.Inset m A d s t n u B)
    (graph : B.normal MvPolynomial.X 0 = g)
    {q : Regalia S.Panel} (maker : q.poly = p.poly * B.poly) :
    k.Flow A d t n u q i j z := by
  intro U coin hs
  exact (h U coin hs).join tr coin folded inset graph maker

end Brocade

namespace Shape.Center.Chronicle

open Dais

variable [ReelBase R] [ReelLegend R] [Orientation R.k] [MarkProper R.p R.k R.n R.E]

lemma Spans.folded {K : c.Chronicle} {L : c.Latch A.T n}
    {witness : ∀ {a}, R.Seal a → S.Scroll c.i a → c.TintPoly → Prop}
    {order : c.TintPoly → S.Scroll c.i 0}
    (sp : K.Spans (@witness) order A d) (m : Bazaar K L)
    (gl : L.Glimpse @witness order) (lift : d.Lifts u) :
    K.market.Folded A d () n c.ermine u := by
  have h := (sp.creates m gl lift (p:=1) (e:=0)
    (.inr ⟨0,MvPolynomial.isHomogeneous_one _ _,rfl⟩)).1
  have eq : c.cape 1 0 = c.ermine := by
    simp [cape, tensor, Regalia.weave]
  rw [eq] at h
  exact K.market.folded_of_song h

lemma Spans.flow [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    {f : S.Flare} {K : f.base.Chronicle} {L : f.base.Latch A.T n}
    {witness : ∀ {a}, R.Seal a → S.Scroll f.base.i a → f.base.TintPoly → Prop}
    {order : f.base.TintPoly → S.Scroll f.base.i 0}
    (sp : K.Spans (@witness) order A d) (m : Bazaar K L)
    (gl : L.Glimpse @witness order) (lift : d.Lifts u)
    (sponsor : K.market.Sponsor A d () n) (body : A.Body) (dv : d.Valid)
    {B} (braid : f.Braided B)
    (ord : ∀ e, bounded.act (f.made e) (Postmark.std R.p R.k R.n R.σ 0).atom =
      order (f.graphCoeff e)) :
    K.market.Flow A d () n u (f.base.ermine.weave f.graph) f.base.i f.m f.made := by
  apply sponsor.flow m.trade body dv _ f.weave_poly
  intro e he
  refine ⟨Flare.braided_cape braid he,(sp.creates m gl lift ?_).2 _ (ord e)⟩
  exact (braid.degree e he).imp_right (fun ⟨k,t,h⟩ => ⟨k,t,by rw [add_comm k] at h; exact h.symm⟩)

end Shape.Center.Chronicle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
