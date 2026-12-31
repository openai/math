module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Answer
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Warm
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Warm.Cool
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo

open PIT FullTest Supply Filter Bursary FairCut
open scoped Ac

open Referee

section
variable {I : Type} {M : Machine I} {s : Station I} {F : Face} {y : Qty} {g : I → Marker}
    {b : Bool} {a : Batch M.N}

theorem prune_warm (w : Wing F s.F y) (h : Warm s b y g a)
    (p : Plain s.U a) (fit : FitsInside s.U F a) (d) :
    Warm {s with F := F, starts := d} b y g (prune F a) := by
  refine ⟨prune_narrow w h.toTwinkle p fit d, w.white,
    h.gate.mono (fun _ t n => t (n.mono w.subset)), h.spare.mono prune_sub, fun e => ?_⟩
  exact (p.and (h.strict e)).mono fun _ v j => by
    rw [prune_word]
    exact crop_le (v.1 j) w.white.supports (v.2 j)

theorem stray_picks (h : Warm s b y g a) (p : Plain s.U a)
    (fit : FitsInside s.U F a) {A : I → Tokens} (e : Picks s.U a.words A) :
    Stray F s y g A := by
  have sub : ∀ᶠ i in s.U.f, A i ⊆ a.use i := by
    filter_upwards [e] with i ⟨j, r⟩
    rw [← r]
    exact a.subset_use i j
  have plain : ∀ᶠ i in s.U.f, (A i).Plain := by
    filter_upwards [e, p] with i ⟨j, r⟩ t
    exact r ▸ t j
  exact ⟨h.gentle e, (fit.and sub).mono (fun _ v => v.1.mono v.2), plain⟩

end

open Emission Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records} {q : Batch (x.machine m).N}
    {F H : Face} {y : Qty} {g : I → Marker} {b : Bool} {u : Fleet (x.machine m)}
    {Q : Plate (x.lamp m)} {h : Ok U m q} {wage : Sb (vault U m h)}

/-- Open up the wage challenges to warm ordinary packets at H
fit for F (`fits_splits` handles the fit requirement
for splittings of allowed packets at F). -/
theorem answer_wide [HaloLaw] (w : Wing F H y)
    (k : Aboard (m.station U H) (x.lamp m))
    (bal : ∀ i, (x.lamp m i).Balanced) (fund : Funded U m.kit u)
    (narrow : ∀ a, Warm (m.station U F) b y g a → Plain U a → Answers F h Q a wage)
    {a} (warm : Warm (m.station U H) b y g a) (p : Plain U a) (fit : FitsInside U F a) :
    Answers H h (extendPrice F Q u) a wage :=
  HaloLaw.extend_price w k bal fund warm.toTwinkle p
    (narrow _ (prune_warm w warm p fit _) (prune_plain p))

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo
