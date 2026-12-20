/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Tour
public import OAI.NumberTheory.RankCircuits.Assembly.Bank
public import OAI.NumberTheory.RankCircuits.Collision.Rich

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

namespace Cab
open ScaleSeq St Filter SQ Eng Collision

variable {F : Cab z} {G : Gear z.rankR} {K : ℝ}

variable {I E : Type} (L : Layout I E) {ε : ℝˢ}

variable [Fintype I] [Fintype E] {ξ : ℝˢ} (M : Compass F ξ ε)
    (χ : Window.Color)

variable [Soundness] [Engine] [Tight] [Setup.Resonance]

theorem Clutch.race (c : F.Clutch G ε K)
    (leg : L.Legal (airspace z))
    (stops : ∀ j, TourStop L M j χ) :
    L.Bound G M.tracks χ (1024*K) := by
  choose B b using c.bank L leg
  choose P t using fun j => c.tour L M j χ leg (stops j)
  let refs (i) : L.d.Reg → (z.main.X ((L.slot i).slot ε)).Flag :=
    fun j => Option.elim j (B i) (fun j => P j i)
  have r (i) : Entrance L.d (L.slot i) F (refs i) := by
    intro j
    cases j with
    | none => exact (b i).invite
    | some j => exact (t j).invite i
  choose T played using fun i => c.games L.d (L.slot i) χ _ (r i)
  let scores i j := F.score L.d (L.slot i) G ε j (refs i j) (T i j)
  have log : L.Ledger G M.tracks χ K scores := {
    net := fun i => (played i).2.2
    bank := fun i => (b i).wins _ ((played i).1 none)
    pay := fun j => (t j).wins (fun i => T i j)
      (fun i => (played i).1 j) (fun i => (played i).2.1 j)
  }
  exact log.bound z.rankR_pos c.charge

theorem Clutch.budget (c : F.Clutch G ε K)
    (u : Por.Span F ξ ε) (hc : Allowed z χ) :
    Budget G M.tracks χ (1024*K) := by
  intro I' E' _ _ L' leg hr
  refine c.race L' M χ leg fun j =>
    ⟨M.rich u L' j χ leg hc hr, M.trips L' leg j, fun i => clean_test (leg.edges i).1, ?_⟩
  refine M.takes L' leg j χ fun _ =>
    M.ticketed _ u _ _ j ?_ ?_ hc hr
  all_goals exact fun rk => (leg.rank rk).2 _
