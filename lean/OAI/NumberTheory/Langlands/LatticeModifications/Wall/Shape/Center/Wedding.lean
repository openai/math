module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.MassProof
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CrossAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Procession
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.EarnAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.RialtoAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Pricing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StockAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Screen

/-!
# Wedding of geometry and terminal moments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}

open AG Space Reservoir Rialto
open scoped Flume

variable {c : S.Center} {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
  [Flume] [TileOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [ChernAPI R.k]
  [ReelBase R] [ReelLegend R]
  {l : ℕ} (d : c.Radium l) (t : c.Tiara z q) (j : c.Jamboree z s q)
  [CourtAPI] [MassAPI R.k] [Mosaic.MossVelvetLaw R.p R.k R.n R.E]
  [FlatAPI R.k] [CycleAPI R.k] [ChowPointAPI R.k]

set_option autoImplicit false
open MvPolynomial

omit [Flume] [CourtAPI] in
private lemma evaluate {ι : Type} (B : Regalia ι) {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ι → A) :
    aeval x (B.normal (X (R := ℚ)) 0) = B.normal x 0 := by
  change (aeval (R := ℚ) x).toRingHom _ = _
  rw [B.map_normal,map_zero]
  exact congrArg (fun y => B.normal y 0) (_root_.funext fun i => aeval_X (R := ℚ) x i)

include d t in
private lemma crew (h : j.seer = t.seer) :
    j.flare.CrestCrew ((c.trim z).highC c.idx) c.readTint := by
  intro k e he hk p hp
  change c.profile.Aux → ℕ at e
  change MvPolynomial c.profile.Leg ℚ at p
  let x := (c.trim z).highC c.idx
  change (1 : ℚ) • (c.train p e).normal x 0 =
    c.readTint (p * q (c.profile.dim - e)) • j.seer.normal x 0
  rw [one_smul, train, Regalia.fringe_normal, h]
  have g := d.stellar t.spec t.star he hk hp
  rw [comp_aeval_apply,map_sub,map_smul,evaluate] at g
  exact sub_eq_zero.mp g

private def turn {D E : Setting R} (v : E.View D) (u : D.Compass) : E.Compass where
  aim l := u.aim (v.project l)
  mem _ := u.mem _
  continuous := u.continuous.comp v.continuous
  smul _ _ h := by rw [v.smul,u.smul _ _ h]

variable [EarnAPI R] [Street.API S] [Clip.PricingAPI S] [AmberKeyAPI R]
  [CrossAPI R] [MarkActionLaws R.p R.k R.n R.E] [WTProgram R] [AmberAPI R]
  [Moment.ReelAPI S]

lemma wedding (fit : z.Fits s) (tr : d.chronicle.Treasure)
    {r} (w : wellspring.Fits r) (p : Regalia S.Panel) (H : p.Homog z.m) (M : p.Monic z.m)
    (e : t.maker.train ((c.trim z).highC c.idx) = p.train ((c.trim z).highC c.idx)) :
    ∃ j : c.Jamboree z s q, j.flare.Festival r ∧ j.maker = p ∧ j.seer = t.seer ∧
      j.form = c.centerForm z p := by
  obtain ⟨b,hb⟩ := Street.API.books c d.chronicle z s fit
  obtain ⟨q',pos,Q,m,cuts,ok⟩ := Clip.PricingAPI.prices z c.idx d.chronicle.market b
  let j : c.Jamboree z s q := {
    form := c.centerForm z p
    aperture := q'.aperture
    Prices := q'.Prices
    maker := t.maker
    seer := t.seer }
  specialize ok (Street.desired c s) j.form
  have deal {A : Ordnance S} (usable : A.Usable) (epoch : A.Epoch) (u : A.D.Compass) (n)
      (tb : d.chronicle.market.Trade A () n) :
      j.flare.toBrocade.Trade A u n ∧
      j.flare.toBrocade.Renders d.chronicle.market A u () n ((c.trim z).deskP c.idx)
        (c.profile.deskQ c.idx Q) := by
    let : Subsingleton R.I := ⟨fun i j => (c.eq i).trans (c.eq j).symm⟩
    have listed : d.chronicle.Listed A.T n := .inl usable.solid
    obtain ⟨assets,honest⟩ := hb.assets A u n tb usable epoch
      (AmberKeyAPI.keyed A epoch.body) listed (d.tells ..)
    exact ok.deal usable epoch tb assets honest
  have ceremony : Ceremony t j d.chronicle := by
    have form : j.flare.form = t.pattern.form d.chronicle.form :=
      (centerForm_agree H M t.maker_homog t.maker_monic e.symm).trans (t.cost d)
    refine ⟨t.braided j rfl,form,
      ⟨t.maker_homog,t.maker_monic,(by
        rw [show j.flare.scale = 1 from rfl, Rat.cast_one, form]
        exact t.warp d),one_ne_zero,?_⟩,pos,?_⟩
    · intro A E v u
      exact ⟨turn v u, fun n U => ok.port (hb.portable A v u _ n U fun _ _ => rfl)⟩
    intro A usable epoch u n tb
    obtain ⟨tm,renders⟩ := deal usable epoch u n tb
    refine ⟨tm,?_⟩
    intro σ _ y hy v hv
    obtain ⟨ins,thin⟩ := EarnAPI.inset cuts t.writ renders tm tb epoch.body hy hv
    exact ⟨ins,thin, EarnAPI.crested cuts t.writ renders tm tb epoch.body hy hv (crew d t j rfl)⟩
  have mount : j.flare.Mount ((c.trim z).highC c.idx) := by
    intro A usable epoch _ _ y hy u v hv U coin n
    have tb := (d.twilled_of_usable tr.blue A n usable epoch).trade
    obtain ⟨tm,renders⟩ := deal usable epoch u n tb
    exact CrossAPI.horizontal cuts t.writ renders tm tb epoch.body hy hv U coin
  have f := (d.marked t j tr ceremony w).1
  exact ⟨{j with maker := p}, f.ride mount e H M,rfl,rfl,rfl⟩

variable [WritAPI R.k] [AtlasAPI]

lemma celebration (stocks : ∀ c : S.Center, ∃ l, ∃ d : c.Radium l, d.chronicle.Treasure)
    {r} (w : wellspring.Fits r) :
    S.Procession r ∧ S.Parade r := by
  have h : S.Procession r := by
    intro c z s q fit _ spec
    obtain ⟨l,d,tr⟩ := stocks c
    exact ⟨spec.tiara,fun t => wedding d t fit tr w⟩
  refine ⟨h,?_,fun c z => z.has_chart, fun c z => c.exists_spec z, ?_⟩
  · intro _ c
    obtain ⟨l,d,tr⟩ := stocks c
    exact ⟨_,d.bare tr w⟩
  · intro c z s q fit pro spec
    obtain ⟨⟨t⟩,all⟩ := h c z s q fit pro spec
    obtain ⟨j,f,_⟩ := all t t.maker t.maker_homog t.maker_monic rfl
    exact ⟨j,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
