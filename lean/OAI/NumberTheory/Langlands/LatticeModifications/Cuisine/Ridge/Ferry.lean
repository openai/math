module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Tram
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Paste
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# Renewal transfer on the tram
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

open Lease Terminus Primetime Stereo

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {T : Theme I} {U : UFrame I} {T' : Theme J} {V : UFrame J}
variable {x : Years K T} {y : Years K T'} {t : Twin}
variable {m : T.Records} {n : T'.Records}
variable {z : Zoom t Z} [GeneralizedBooleanAlgebra Z]
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {r : Recipe U (x.lamp m) Z} {v : Recipe V (y.lamp n) Z}
variable {k : Bool → XP.Narrow x} {e : Bool → XP.Narrow y}

private lemma pot_plan [Pot] (a : PairRoom z p s r k) (i) :
    PaidPlan.Plan m t.face z.σ.Wide (bay z.σ i) (bay z.σ (!i))
      (k i) (z.aperture i) r :=
  Pot.plan a.ready (bay_avenue a.sound i) a.live a.switching (a.backed i)

private lemma prim (a : PairRoom z p s r k) (i) : Primed U p s (subface t i) m := by
  cases i
  · exact a.ready.l
  · exact a.ready.r

private lemma unpack : Licence z r k ↔ ∀ i,
    (salary z r k i).Lasts (m.station U t.face) (x.viewer m) (wetRoute z k U m i) ∧
    (salary z r k i).Lasts (m.station U t.face) (x.viewer m) (dryRoute t x U m (!i)) :=
  ⟨fun h i => ⟨h.paid i, h.bare i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

variable [HarborCore] [OpenWater] [Pot]

private lemma cross_licence (a : PairRoom z p s r k) (a' : PairRoom z q s v e)
    {B : Bight (x.harbor U t.face m) (y.harbor V t.face n)} {c}
    (h : Along (Lease.plan z) (car t r k) (car t v e) B c)
    (wet : ∀ i g, Mirror B (drops (k i) (subface t i) m g) (drops (e i) (subface t i) n g))
    (dry : Mirror B (yearPolicy p m) (yearPolicy q n)) :
    Licence z r k ↔ Licence z v e := by
  rw [unpack, unpack]
  apply forall_congr'
  intro i
  obtain ⟨br⟩ := h.bridge
  obtain ⟨l,g⟩ := channel br a.ready.xy a'.ready.xy a.live a'.live
    (bay_avenue a.sound i) (pot_plan a i) (pot_plan a' i)
    (rain (a.backed i)) (rain (a'.backed i)) (prim a (!i)) (prim a' (!i)) h.pass
    (fun aim => (h.tie i).compares aim) (wet i) dry
  exact and_congr l g

variable [Coast] (law : Whistle)
include law

private lemma hop_licence (a : PairRoom z p s r k) (a' : PairRoom z q s v e)
    {b : U.Branch V} {f : Shift x b y} {c} (h : PairHop z f c p q s r v k e) :
    Licence z r k ↔ Licence z v e := by
  apply cross_licence a a' (h.along law a a')
  · intro i
    exact drops_calendar h.positional h.plug ((h.tw i).mono fun _ tw ok => (tw ok).spark)
  · exact mirror_calendar h.positional h.plug h.air.ignited.replicate

private lemma stair_licence {n : T.Records} {v : Recipe U (x.lamp n) Z}
    (a : PairRoom z p s r k) (a' : PairRoom z p s v k) (h : PairStair z p s r v k) :
    Licence z r k ↔ Licence z v k := by
  have r := h.toStair.rise
  have l := a.ready.xy
  have g := a'.ready.xy
  exact cross_licence a a' (h.along law a a')
    (fun i => drops_rise l g r (h.aligns i))
    (mirror_rise_years l.geo l g r)

lemma renewal : Lease.RenewLaw where
  hop a b h := hop_licence law a b h
  stair := stair_licence law

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
