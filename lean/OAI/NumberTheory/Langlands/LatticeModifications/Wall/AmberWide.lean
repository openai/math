module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Tear
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Unravel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Synthesis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTIssueAPI.IssueAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI

/-!
# Parametric assembly of Amber

Use `amberPad` and then `AmberPad.api`.

## Trace identity from crests for the witnesses

`Royal` charges each degree/color/coin via crests for Garnish trains
of suitable TintPoly witnesses. `induce` derives Fret: voices
`SpanVoice` already let us sing for the bare price, and cutting by inset
preserves the song at the new price; applying the crest identity (`Song.scale`)
tunes the corresponding contribution to the royalty of that Garnish.

Then `royal` verifies the royalty criterion from the Radium witness and stitch
rules via Crested, or if Clear via explicit form of the witness in the only
needed degree and a normal polynomial identity (`clear_eq`).

## Paperwork

`made_grade` and grade arithmetic use braid degree constraints. The pad
bundles span output constructed for every home Lamp, for arbitrary
witness and order (conditional on Glimpse/Bazaar); by
`WTIssueAPI` hatches are honored since they use years above the floor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

open AG Space Ordnance MvPolynomial

variable {R : Roster} {S : Shape R} (f : S.Flare)
    {σ : Type} [Finite σ] {A : Ordnance S} {d : Dial S σ} {c : f.Seal A.D}

section

variable {n : ℕ+} {u : S.Panel → σ → ℝ}

/-- Sufficient for Crest: identity of polynomials, rather than just
identity with support. -/
lemma crest_of_eq (body : A.Body) (dv : d.Valid)
    (tr : f.toBrocade.Trade A c n)
    {p : f.base.TintPoly} {e : f.base.Garnish} {r : ℚ}
    (eq : f.scale • (f.base.train p e).normal X 0 =
      (r • f.seer.normal X 0 : MvPolynomial _ ℚ)) :
    f.Crest A d c n u p e r := by
  intro U coin
  filter_upwards [tr.ever_depth body dv coin] with Y ⟨v,_,_,price⟩
  let Q := (A.alcove d).q Y
  refine ⟨v,price,?_⟩
  have h := congrArg (aeval (fun t => Q.desk.deriv (Q.horPane u t))) eq
  rw [map_smul,map_smul, Q.aeval_horPane, Q.aeval_horPane] at h
  rw [h, sub_self]
  exact .zero _

lemma crest_zero (body : A.Body) (dv : d.Valid)
    (tr : f.toBrocade.Trade A c n) (e : f.base.Garnish) :
    f.Crest A d c n u 0 e 0 := by
  apply f.crest_of_eq body dv tr
  simp [Center.train,Regalia.fringe_normal, Center.tensor]

end

section
variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
    [MarkProper R.p R.k R.n R.E] [MarkGrade R.p R.k R.n R.E]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    [ChowPointAPI R.k] [CycleAPI R.k] [FlatBasic R.k]
    [ReelBase R] [ReelLegend R] [PostmarkAPI R.p R.k R.n R.E]
    [R.Valid] [Subsingleton R.I] [Filter.NeBot (Filter.atTop : Filter A.Rig)]
    {witness : ∀ {a}, R.Seal a → S.Scroll f.base.i a → f.base.TintPoly → Prop}
    {order : f.base.TintPoly → S.Scroll f.base.i 0}

def royalty (e : f.base.Garnish) {a} (ξ : S.Scroll f.base.i a) (z : R.Seal a) : ℚ :=
  z.weight (bounded.act (f.made (f.base.profile.dim - e)).transpose ξ)

def Royal (witness : ∀ {a}, R.Seal a → S.Scroll f.base.i a → f.base.TintPoly → Prop)
    (d : Dial S σ) (c : f.Seal A.D) (n : ℕ+) (u) :=
  ∀ e, e ≤ f.base.profile.dim → ∀ q : ℕ, q + ∑ t, e t = f.m →
    ∀ {a} (ξ : S.Scroll f.base.i a),
    ξ.HasDegree ((q : ℤ) - wordDim f.base.profile.word) →
    ∀ z, ∃ p, witness z ξ p ∧ p.IsHomogeneous q ∧ f.Crest A d c n u p e (f.royalty e ξ z)

lemma induce {K : f.base.Chronicle} {B}
    (spans : K.Spans (@witness) order A d)
    (body : A.Body) (dv : d.Valid)
    (braid : f.Braided B)
    (tr : ∀ n, f.toBrocade.Trade A c n)
    (step : ∀ n, ∀ u, d.Lifts u →
      (∃ L : f.base.Latch A.T n, Dais.Bazaar K L ∧ L.Glimpse @witness order) ∧
      f.toBrocade.Inset K.market A d () c n u B ∧ f.Royal (A:=A) (@witness) d c n u)
    (st : ∀ e, WTProgram.State A d f.base.i f.m e)
    (gr : ∀ e, e ≤ f.base.profile.dim →
      (f.made (f.base.profile.dim - e)).transpose.HasDegree
        ((wordDim f.base.profile.word : ℤ) + (∑ t, e t : ℕ) - f.m)) :
    f.toBrocade.Fret A d c f.m f.seer f.base.i f.made f.scale := by
  apply Brocade.fret_of_intones tr braid.scale _ (fun _ _ => st _) gr
  intro u lift e he q hq a ξ deg
  obtain ⟨w,voice⟩ := spans.voices deg e
  have honors := voice.honors
  have issued := voice.issued
  rw [hq] at honors issued
  refine ⟨w, honors, issued, voice.fine,voice.framed, ?_⟩
  intro δ b coin z n
  have U := voice.territory δ coin z
  obtain ⟨⟨L,m,gl⟩,inset,royal⟩ := step n u lift
  obtain ⟨p,wit,hom,crest⟩ : ∃ p : f.base.TintPoly,
      z.elim (p = 0) (fun z => witness z ξ p) ∧ p.IsHomogeneous q ∧
      f.Crest A d c n u p e (z.elim 0 (f.royalty e ξ)) := by
    cases z with
    | some z => exact royal e he q hq ξ deg z
    | none => exact ⟨0,rfl,isHomogeneous_zero .., f.crest_zero body dv (tr n) e⟩
  have song := (voice.sings m gl lift hom wit δ coin).cut m.trade U inset
  exact song.scale (tr n) braid.scale (crest _ U)

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    [TileOrientationLaws R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [PairProper R.p R.k R.n R.E] [ChernAPI R.k]

lemma made_grade {B} (braid : f.Braided B) (e : f.base.Garnish) (he : e ≤ f.base.profile.dim) :
    (f.made (f.base.profile.dim - e)).transpose.HasDegree
      ((wordDim f.base.profile.word : ℤ) + (∑ t, e t : ℕ) - f.m) := by
  let i : ℤ := (∑ t, e t : ℕ) - (f.m : ℤ)
  have g : (f.made (f.base.profile.dim - e)).HasDegree i := by
    rcases braid.degree (f.base.profile.dim - e) (fun _ => Nat.sub_le ..) with zero | ⟨j,hom,eq⟩
    · rw [made,zero,map_zero]
      intro _ U _ _ _ _ _ j _ _
      simp
    have count : (∑ t, (f.base.profile.dim - e) t) + ∑ t, e t =
        ∑ t, f.base.profile.dim t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (he t)
    have dim := f.base.dim_split
    rw [f.dim,Center.tileDim] at dim
    have ee : i = - (f.base.a.dim : ℤ) + j := by dsimp [i]; omega
    rw [ee]
    exact f.base.a.imprint_degree R.p R.k hom
  convert Corr.transpose_degree g using 1
  rw [wordDim_nil]
  dsimp [i]
  omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space MvPolynomial

variable {R : Roster} {S : Shape R}

lemma Center.train_zero_normal (c : S.Center) (r : ℚ) :
    ((c.train (r • (c.a.normal X 0 : c.TintPoly)) 0).normal X 0 :
      MvPolynomial S.Panel ℚ) = r • c.ermine.normal X 0 := by
  rw [train, Regalia.fringe_normal,c.tensor_eval,map_smul,c.ermine_normal]
  have eq : aeval (c.lining X) (c.a.normal X 0 : c.TintPoly) =
      (c.a.normal (c.lining X) 0 : MvPolynomial S.Panel ℚ) := by
    simpa [Function.comp_def] using c.a.map_normal X
      (aeval (R:=ℚ) (c.lining (X : S.Panel → MvPolynomial S.Panel ℚ))).toRingHom 0
  rw [eq]
  simp

namespace Flare

lemma half_dim [S.NoAux] (f : S.Flare) : f.base.a.dim = f.m := by
  have := f.base.dim
  rw [f.dim] at this
  omega

variable (f : S.Flare) [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [Orientation R.k] [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]

variable [TileOrientationLaws R.p R.k R.n R.E]

lemma clear_eq [S.NoAux] (seer : f.seer = f.base.ermine) (graph : f.graphCoeff 0 = 1)
    (scale : f.scale = f.base.a.selfScalar)
    {a : ℕ} (ξ : S.Scroll f.base.i a) (z : R.Seal a) (e : f.base.Garnish)
    (i : ℕ) (hi : i + ∑ t, e t = f.m)
    {p : f.base.TintPoly} (hp : i = f.base.a.dim →
      p = (f.base.a.tear z ξ) • f.base.a.normal X 0) :
    f.scale • (f.base.train p e).normal X 0 =
      (f.royalty e ξ z • f.seer.normal X 0 : MvPolynomial S.Panel ℚ) := by
  let : IsEmpty f.base.profile.Aux := f.base.bare
  obtain rfl : e = 0 := Subsingleton.elim ..
  have ee : f.base.profile.dim - 0 = (0 : f.base.Garnish) := Subsingleton.elim ..
  have index : i = f.base.a.dim := by rw [f.half_dim]; simpa using hi
  rw [hp index, Center.train_zero_normal, smul_smul, scale, seer,
    Mosaic.tear,mul_div_cancel₀ _ f.base.a.selfScalar_ne,
    royalty,ee,made,graph,Mosaic.imprint_one]

end Flare
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

/-!
## Assembly of Amber
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape Lamp Mint Ordnance

lemma Ordnance.Epoch.rigs {R : Roster} {S : Shape R} {A : Ordnance S} (ep : A.Epoch) :
    Filter.NeBot (Filter.atTop : Filter A.Rig) := by
  have : Nonempty A.Rig := ep.armed.policy.inhabited
  have : IsDirectedOrder A.Rig := ⟨ep.armed.upper⟩
  infer_instance

section

variable (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [Good (pt R.k)] [MarkProper R.p R.k R.n R.E] [MarkActionLaws R.p R.k R.n R.E]
    [ReelBase R] [ReelLegend R] [WTProgram R]

structure AmberPad : Prop where
  spans {S : Shape R} {σ : Type} [Finite σ] (A : Ordnance S) (d : Dial S σ) :
    A.D.Portrait → A.Epoch → d.Valid →
    ∀ (c : S.Center) (K : c.Chronicle),
      (∀ (witness : ∀ {a}, R.Seal a → S.Scroll c.i a → c.TintPoly → Prop)
        (order : c.TintPoly → S.Scroll c.i 0), K.Spans @witness order A d) ∧
      ∀ j e, WTProgram.State A d c.i j e

theorem amberPad
    [R.Valid] [ChowCharge R.k]
    [PostmarkAPI R.p R.k R.n R.E] [ProperCancel (Space R.k)]
    [ReelWarm R] [ReelLegible R] [MarketAPI.{1} R] [ReportAPI.{1} R]
    [GD.FloorAPI R.k] [CarryAPI R.toGround]
    [WTIssueAPI R] [WTBasicAPI R]
    (gear : ∀ (S : Shape R) [Subsingleton R.I],
      HomeAPI R ∧ CrownAPI S ∧ S.RoadAPI) :
    AmberPad R where
  spans := by
    intro S σ _ A d por ep dv c K
    let := c.unique
    obtain ⟨_,_,_⟩ := gear S
    have ready : A.WTReady := ⟨inferInstance,ep.body,por⟩
    refine ⟨fun _ _ => ?_, WTBasicAPI.state A ready d dv c.i⟩
    let H : A.Dais d := ⟨ep.body,dv⟩
    have h : H.Willing := by
      intro i j e a ξ w
      exact WTIssueAPI.honors ready dv e ξ (w.high.trans w.year.2.2) w.recipe
    exact h.spans por K _ _

variable {R} [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    [ChernAPI R.k]
    [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

section
omit [MarkProper R.p R.k R.n R.E] [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]

omit [ChernAPI R.k] in
lemma Shape.Center.Chronicle.Twilled.bazaar {S : Shape R} {c : S.Center}
    {K : c.Chronicle} {A : Ordnance S} {n} (s : K.Twilled A n) :
    Dais.Bazaar K (K.latch _ _ s.listed) :=
  ⟨s.listed,rfl,s.loose,s.trade⟩

lemma Shape.Flare.royal
    [ChartChow R.k] [Center.RadiumAPI R] [TileOrientationLaws R.p R.k R.n R.E]
    {S : Shape R} (f : S.Flare)
    {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ} {c : f.Seal A.D} {n u}
    (mode : f.Clear ∨ f.Crested A d c n u f.base.readTint)
    (body : A.Body) (dv : d.Valid)
    (tr : f.toBrocade.Trade A c n) :
    f.Royal (A:=A) f.base.Witness d c n u := by
  intro e he q hq a ξ deg z
  obtain ⟨ρ⟩ := Center.RadiumAPI.nonempty f.base 0
  obtain ⟨p,h,hom,hp⟩ := ρ.witness z deg
  refine ⟨p,h,hom,?_⟩
  rcases mode with clear | crest
  · let := clear.noAux
    exact f.crest_of_eq body dv tr
      (f.clear_eq clear.seer clear.graphCoeff clear.scale ξ z e q hq hp)
  have hc := crest q e he hq p hom
  rwa [ρ.stitch h] at hc

end

theorem AmberPad.api
    [R.Valid] [PostmarkAPI R.p R.k R.n R.E]
    [MarkGrade R.p R.k R.n R.E] [ChowPointAPI R.k] [CycleAPI R.k] [FlatBasic R.k]
    [TileOrientationLaws R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [PairProper R.p R.k R.n R.E] [ChartChow R.k] [Center.RadiumAPI R]
    (pad : AmberPad R) : AmberAPI R where
  folded := by
    intro S c K A n σ _ d u s por ep dv lift
    exact ((pad.spans A d por ep dv c K).1 _ _).folded s.bazaar s.glimmer lift
  issues := by
    intro S f K B A n σ _ d braid s por ep dv
    exact Brocade.issues_of_flow fun u lift =>
      ((pad.spans A d por ep dv _ K).1 _ _).flow s.bazaar s.glimmer lift
        (s.trade.sponsor ep.body dv) ep.body dv braid (fun _ => rfl)
  amber := by
    intro S f K B braid laced
    constructor
    · intro A σ _ d c usa ep dv
      rw [Brocade.makes_iff]
      intro n
      obtain ⟨s,_,step⟩ := laced A usa ep c n
      apply Brocade.issues_of_flow
      intro u lift
      have fold := ((pad.spans A d usa.portrait ep dv _ K).1 _ _).folded s.bazaar s.glimmer lift
      have flow := ((pad.spans A d usa.portrait ep dv _ K).1 _ _).flow s.bazaar s.glimmer lift
        (s.trade.sponsor ep.body dv) ep.body dv braid (fun _ => rfl)
      exact flow.join s.trade fold (step d dv u lift).1 braid.graph braid.maker

    · intro A σ _ d c usa ep dv
      let := f.base.unique
      have := ep.rigs
      obtain ⟨spans,st⟩ := pad.spans A d usa.portrait ep dv _ K
      refine f.induce (spans f.base.Witness f.base.dispatch)
        ep.body dv braid (fun n => (laced A usa ep c n).2.1) ?_
        (st _) (f.made_grade braid)
      intro n u lift
      obtain ⟨s,tr,step⟩ := laced A usa ep c n
      obtain ⟨ins,mode⟩ := step d dv u lift
      exact ⟨⟨_,s.bazaar,s.glimmer⟩,ins,f.royal mode ep.body dv tr⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
