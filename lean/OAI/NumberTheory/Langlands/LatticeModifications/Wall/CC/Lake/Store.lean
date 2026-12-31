module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Duty
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Warp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Crystal.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Boreal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Retail
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shop

/-!
# Shop assembly from the orientation formula
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

open Sampling
open scoped OnPeak

@[expose] def Honors (law : License R) : Prop :=
  ∀ {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C}
    (cr : Y.Crest ct) (J : Y.Spar),
    cr.Correct J → law.Certifies cr J (J.Contributes ct)


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable [ChartDimAPI R.k] [ECyAPI R.k]

variable [Cup.API R.k] [AreaAPI R] [Good (pt R.k)]
variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]


variable [ReadingAPI] [MotionAPI] [TubeAPI] [HarborAPI]
variable [GD.TileAPI R.k] [WesterlyLaw] [Headwind R] [LoftAPI S] [Crewed.ClimateAPI S]
  [RowsAPI R.k] [PeakGeoAPI S] (law : License R) [Licensed R law]
attribute [local instance] Headwind.rock Headwind.vista

lemma trading [NeZero X.O.level]
    (honor : Honors law) (pair : ButtonPairAPI) (alt : S.Altitude X.O.level)
    (flow : X.skiff.Valid → ∀ (b : Bridge X) (w : Floe X) (z : tide X),
      Match w X.skiff.current z → b.deck.Flow z) :
    X.Trading := by
  intro r tile valid C μ wt k rate F e h G hp Φ δ hd ε he
  obtain ⟨j,hj⟩ := r.shake
  let b := bridge j (calm X (Headwind.meadow S))
  obtain ⟨w⟩ := floe b.calm (PeakGeoAPI.openImm f) k.fertile
  obtain ⟨s,bound,c,tax⟩ := duty b w k rate (flow valid b w) G Φ
  obtain ⟨rows⟩ := X.sound.climate.rows
  have lo : 1 ≤ (X.O.level : ℕ∞) := by exact_mod_cast NeZero.one_le
  let cr := (spiral f b.deck X.pos).crest (b.play h)
  have lift : Inflates b.spar X.pos f D.T D.N := b.perch.lifts
  have lit : Lit D.T D.N (b.play h) := b.perch.lit h
  have cert := honor cr b.spar (WesterlyLaw.correct b.valid (lift.loft h lit))
  refine retail (P:=X.dome) h (ready _) (Headwind.button R) pair
    (b.stationary h (ready _)) rows lo b.projection law cert alt b.valid
    (lift.compatible h lit) (spiral_expected _ h lit.t) ?_
    c.selects (c.tiled tile) c.still (c.shelter _)
    (clings b h w s bound hd) (fun d a u v => ⟨d,a,rfl,u,v⟩)
    (c.positive tile hp) ?_ tax (le_add_of_nonneg_right he.le)
  · intro i m
    exact ⟨_,b.pay h rows hj i m, fun d a => b.flame_fare h a d i m⟩
  · rw [k.dim,Nat.card_eq_fintype_card,S.card_rung]

lemma store [S.OrbitLaw]
    (honor : Honors law) (pair : ButtonPairAPI)
    (flow : ∀ {A : Ordnance S} {f} (X : A.PeakBody f) [NeZero X.O.level],
      X.skiff.Valid → ∀ (b : Bridge X) (w : Floe X) (z : tide X),
      Match w X.skiff.current z → b.deck.Flow z) :
    Shop S := by
  obtain ⟨n,h⟩ := S.altitude
  exact ⟨n,fun X _ hn => trading X law honor pair (h _ hn) (flow X)⟩

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
