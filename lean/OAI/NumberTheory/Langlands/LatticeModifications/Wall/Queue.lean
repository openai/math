module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Runway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Ready for a summit

Combining support criteria on high ordnance at a shape.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter
open scoped Flume

variable {R : Roster} {S : Shape R} [Flume] [Vent]

structure Ordnance.Kiosk (A : Ordnance S) : Prop where
  sells {f} {F : A.Fort f} : F.Vetted →
    ∀ {ν}, A.D.Balanced ν → ∀ (i) {k : FieldOver R.toGround} {e : Season f k},
      e.Active A.T A.N →
      (F.X i).dome.TradesFull (fun w => (F.X i).farm.hrz (-S.signed w)) e
        ((F.vault ν).crop i) (A.D.weight ν)

lemma Shape.eventually_kiosk (rate : S.RateAPI) (shop : Shop S) :
    ∀ᶠ A in S.ordHigh, A.Kiosk := by
  obtain ⟨n,t⟩ := shop.high
  filter_upwards [S.eventually_ge n] with A h
  constructor
  intro f F v ν b i k e a
  have ne : NeZero (F.X i).O.level := ⟨(show 0 < _ from v.solid.high.trans (F.X i).high).ne'⟩
  exact t (F.X i) (h.trans (F.X i).high)
    (v.solid.resilient i) (v.solid.policy.day i).tiled (v.skiff i) (v.minted b i)
    (rate.root _ (F.X i).sound.layer b) a

structure Ordnance.Queue (A : Ordnance S) : Prop where
  pos (j) : 0 < S.panelDim j
  runway : A.Runway
  forge : A.Forge
  vet {f} {F : A.Fort f} : F.Solid → F.Vetted
  kiosk : A.Kiosk

def Shape.Power (S : Shape R) : Prop :=
  S.RankOne → (∀ j, 0 < S.panelDim j) → ∀ᶠ A in S.ordHigh, A.Queue

open AG Tangent in
lemma Shape.power {r : Reservoir} (flows : r.Flows)
    (law : CotangentLaw) (rule : CoordinateRule R.k)
    (rise : RiseHeightAPI S) (fort : FortAPI S)
    (hinge : S.HingeAPI) (vault : S.VaultAPI)
    (rate : S.RateAPI) (shop : Shop S) :
    S.Power := by
  intro h pos
  filter_upwards [Shape.eventually_runway flows law rule rise fort h,
    hinge.forge h, vault.vetted h pos, Shape.eventually_kiosk rate shop]
    with A run forge vet kiosk
  exact ⟨pos, run, forge, fun solid => vet _ solid, kiosk⟩

lemma Shape.Power.bound (h : S.Power) :
    ∃ n : ℕ, S.RankOne → (∀ j, 0 < S.panelDim j) →
      ∀ A : Ordnance S, n ≤ A.floor → A.Queue := by
  by_cases h' : S.RankOne ∧ (∀ j, 0 < S.panelDim j)
  · obtain ⟨n,b⟩ := Shape.eventually_ordHigh.mp (h h'.1 h'.2)
    exact ⟨n,fun _ _ => b⟩
  · exact ⟨0,fun r p => (h' ⟨r,p⟩).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
