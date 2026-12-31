module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Statute
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Activation interface to ordinary toll economics

Abstract the state of the work after activating a sampler against
a player. Does not require a particular source of the currency or
even calibrated sale availability yet (see Statute).

`VitalAt` / `UnboundedAt` for a player and lens.
Hoisting from player to farm via an eligible polarization gives
a Warrant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

universe u v
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type u} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {O : Layer Q} {M : Farm O}
  {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul


/-- Commitments of a station surface to rectangular pole bills.
Upper-law universal in slot set for convenience at reindexing. -/
structure Treasurer (r : Station I l y) (a : Badges) (v : Viewport U)
    (P : Surface (U.Sky (r.poses a)) A) : Prop where
  valid : r.Valid U a
  fund : FundCriterion P
  upper {Z} (b : Stand r.v Z) : b.Good U r.v0.tariff → b.Staffed r a U →
    b.Upper r a v P

variable (r : Station I l y) (a : Badges) (v : Viewport U)
  (P : Surface (U.Sky (r.poses a)) A)
  (w : Watcher r.v Q) (hv : w.view.Views a.slots) (f : Lens C)

/-- Toll power and deep filling, at unit width. -/
structure LiveCash : Prop where
  toll (h g : Sticker (l.setting B).plaques C.Strings)
      (T : Booth (l.setting B).plaques C.Strings) (t c : ℝ) (ht : 0 < t)
      (M : Layout l y a.slots) (act : M.Active r.v0.tariff U r.v) :
    f.Steady c → h.Regular C.ball c → g.Regular C.ball c →
    f.Trap h → T.ball = C.ball → f.Flashes T h g t →
      (w.wharf r a hv rfl C (ordinary l B) .ord M v P).TollLaw
        ((ordinary l B).port T (VG l.field.K)) h.atD g.atD t
  fill (h : Sticker (l.setting B).plaques C.Strings) (c d : ℝ) (dp : 0 < d) :
    f.Steady c → h.Regular C.ball c → f.Trap h →
    ∀ x, (w.roll r a hv C (ordinary l B) (.depth d)).Strikes P x h.atD →
      (w.roll r a hv C (ordinary l B) .ord).Strikes P x h.atD

structure LongCash : Prop where
  toll (T : Booth (l.setting B).plaques C.Strings) (c ξ H : ℝ) (xp : 0 < ξ) (high : 0 < H)
      (M : Layout l y a.slots) (act : M.Active r.v0.tariff U r.v) :
    f.Steady c → T.ball = C.ball →
    (∀ A : ℝ, ∃ K : ℝ, A < K ∧ f.Trap ((fun _ _ => K) : Sticker (l.setting B).plaques C.Strings) ∧
      f.Shot T (fun _ _ => K) (fun _ _ => 0) 1 1 ξ 0) →
    (w.wharf r a hv rfl C (ordinary l B) .deep M v P).TollLaw
      ((ordinary l B).port T (VG l.field.K)) (fun _ _ => H) (fun _ _ => 0) 1

structure VitalAt : Prop extends Treasurer r a v P where
  width : Tendsto v.width U.f (𝓝 1)
  sees : w.view.Sees r.v0 C
  cash : LiveCash r a v P w hv f

structure UnboundedAt : Prop extends Treasurer r a v P where
  width : Tendsto v.width U.f atTop
  sees : w.view.Sees r.v0 C
  cash : LongCash r a v P w hv f
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
