module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Radar
public import OAI.NumberTheory.Langlands.Marquee
public import OAI.NumberTheory.Langlands.BUP.Fleet
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Reading the packed scanner

Column catalogs on the orthant; evaluate at a standard window (identity
route). Packed lights give a radar. To detect bulk, pass to probe bulk,
then use reflection of band at one price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG _root_.Filter Probe Lab BUP

set_option autoImplicit false


variable {L : Type} (W : UFrame L) {σ : Type} [Fintype σ] {d : σ → ℕ}
    (V : L → Venue (orthant σ)) {N : L → Metal}
    (j : ∀ i, Light (V i).C (N i) d)

local notation "B" => Catalog.family W V

structure Polar (b : ℕ) : Prop where
  good (i) : (N i).Good
  stock : (B).Stock b
  glows {z} : z ∈ (orthant σ).tube →
    ∀ᶠ i in W.f, Light.Glows (j i) ((V i).P.price z) z 1

namespace Polar

abbrev float := Light.pack (B).bup j

variable {W V j} {b : ℕ} (p : Polar W V j b)
include p

theorem marquee {z} (hz : z ∈ (orthant σ).tube) :
    Light.Marquee B j z z 1 := by
  refine .one p.good ?_ hz ?_
  · exact subset_closure hz
  filter_upwards [p.glows hz,p.stock.lot] with i g l
  change Light.Pays (V i) (j i) z z 1
  refine ⟨one_pos, ?_⟩
  intro _ k X
  rw [(show (V i).P.Bench b from l.bench).fare_eq hz]
  exact (g.shows k).fare X

variable [PackLaw]

theorem glowsPack {z} (hz : z ∈ (orthant σ).tube) :
    Light.Glows (float W V j) ((B).book.P.price z) z 1 :=
  (p.marquee hz).glows p.stock.inPrint hz

theorem wetBulk (x : ∀ i, (V i).C.Obj)
    (h : ∀ᶠ t in atTop, (Metal.bup W N).Bulk
      (fun i => ((j i).obj (x i)).ob (corner d t))) :
    (B).bup.Bulk x := by
  let := p.stock.ci
  have z := (orthant σ).base_mem
  have m := p.marquee z
  have k := PackLaw.bulk W N d (fun i => (j i).obj (x i)) h
  refine m.bulk p.stock.inPrint z ?_ k
  obtain ⟨a,c,event⟩ := (m.compact.priced.bulk.mp k).band
  refine ⟨a,c,?_⟩
  filter_upwards [event,p.glows z] with i e g
  have f := g.shows (p.good i)
  exact ⟨f.high_iff.mp e.1,f.low_iff.mp e.2⟩

theorem have_fleet : Nonempty ((B).bup.Fleet (Metal.bup W N)
    (fun i => (j i).rep) (float W V j).rep) := by
  apply Fleet.fleet_iff.mpr
  have e : (fun i => DMap.mk (j i).rep) = j := funext fun i => DMap.mk_rep (j i)
  erw [DMap.mk_rep, e]
  exact (p.marquee (orthant σ).base_mem).spin p.stock.inPrint

def fleet := p.have_fleet.some

variable [ScannerLaw]

theorem scanGood : (Scanner.scan (Metal.pack W N) (float W V j)).Good := by
  let := p.stock.ci
  have g := Metal.pack_good (U := W) p.good
  refine ScannerLaw.good g fun _ hz =>
    ⟨_,_, (p.stock.inPrint.complete hz).directComplete,(p.glowsPack hz).shows g⟩

def radar : Radar (B).bup N (Pt := σ → ℚ) atTop where
  read t := (float W V j).h ⋙ eval ℚ d _ t
  good := p.scanGood
  wet t i := (j i).h ⋙ eval ℚ d _ t
  ferry t := p.fleet.ferry (corner d t)
  tank := by
    let := p.stock.ci
    exact ⟨(Metal.matchesNow ..).valid,(Metal.matchesNow ..).thin⟩
  bulk := p.wetBulk

end Polar
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
