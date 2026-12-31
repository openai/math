module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Headline
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Yarn
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# ARuler, implementation

Era issue as in `../Pair/Illum/Dawn` + Pilot; then specialize Tale.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open DG Emission Supply PIT Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {F : Face} {c : Seal.Mode}

namespace Dress
variable {d : Dress f U F c}

omit [Db.Law] in
private lemma tracks (b : d.O.fol.Bound) : (d.liner b).Tracks where
  scale := AF.scales_id _
  split _ _ _ := ⟨_,(rowIso _ _ _ _ _).hom_inv⟩
  ray _ _ _ _ _ _ := (f.setting U).plan.totalMap_hom ..
  stroke _ _ _ _ := (f.setting U).plan.totalMap_hom ..

variable [DayLaw] [CastLaw] [Bare.Hand]

omit [Db.Law] in
private lemma bound (a : d.Age) : d.O.fol.Bound := by
  obtain ⟨_,_,_,h⟩ := a
  intro x p g
  have w := h.prod.toStocked
  obtain ⟨l,hl⟩ := h.clearView.capped (d.O.fol.bill.plate x p.val)
    ((w.lit g).valuable le_rfl w.basic.heading)
  refine ⟨l,hl.mono fun i hi => ?_⟩
  let v := (d.y.viewer d.m).lamp i
  change len _ (v.eye.eval (_)) ≤ l at hi
  have e : v.eye.scale = 1 := ((f.binding I).fits i).one
  rw [Bench.Eye.len_eval,e,one_mul] at hi
  exact hi

private lemma paid [CanvasLaw] [RankCoinLaw] [ScreenLaw] (a : d.Age) : d.Paid := by
  have b := bound a
  obtain ⟨_,s,_,h⟩ := a
  have v : d.O.fol.bill.Production F.cone (F.light s) := h.prod
  have o : d.O.fol.Open := ⟨rfl,h.scenery.regionSeed⟩
  have : d.O.fol.U.CI :=
    let ⟨_,hv⟩ := h.decks.nonempty
    (h.decks.valid.tempo _ hv).ci
  constructor
  · exact Folio.Headline.ready (m := c) (l := f.binding I) v (tracks b)
  · intro e r
    have bb : ∃ p a, (d.prompt e b r).Billboard p a :=
      Folio.Headline.billboard (d := fun _ => f.scale) (l := f.binding I)
        (m := c) (n := d.liner b) e.step e.z r v o (tracks b)
    obtain ⟨p,A,g⟩ := bb
    obtain ⟨cue,plays,jitter⟩ := g.plays
    exact ⟨⟨b,A,cue,plays,jitter,p,g⟩⟩
  · intro e r k
    exact ⟨⟨_,v.valid⟩,k.plays,k.jitter,k.billboard.choose_spec.revel⟩

end Dress

public theorem theater [DayLaw] [CanvasLaw] [CastLaw] [Bare.Hand] [RankCoinLaw] [ScreenLaw]
    [API] [Golden] : Theater f U F c where
  paid := Dress.paid
  salary {d d'} h h' a {e _ _} k k' := by
    have w := (Dress.paid h).legitimate k
    have w' := (Dress.paid h').legitimate k'
    obtain ⟨v,m⟩ := API.transfer (M := d.M) (R := d'.M.R) (j := a.incl) (k := .id _)
      (a := k.pan) (b := k'.pan) (d := a.φ) a.ferry w w' a.shows
    refine ⟨⟨v,m,fun p p' σ x hx hx' => ?_⟩⟩
    -- Stage definal conversions through dress pan on each side for speed.
    let σ' : AT ((acFunctor a.φ.h).seq (k'.pan.prompt.Γ p')) (k.pan.prompt.Γ p) := σ
    exact m.agree (p := p) (q := p') σ' w w' (fun _ _ t => e.step.stock.stored.supports_top t)
      x hx hx' (Golden.unital w w' m x)

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
