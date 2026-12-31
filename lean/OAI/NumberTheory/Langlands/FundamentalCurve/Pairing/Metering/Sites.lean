module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Fly
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.PowerMill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.LiftSetupRules

/-!
# Stack and powers have detectors
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open _root_.CategoryTheory Forms Sites Filter Topology HeckeLFunctions HeckeLFunctions.Lift

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}

variable [K.G.Top] (l : (K.g.stage (K.ord 1).c).Localizes 1 K.s)
  (v : K.Valid)
include l v

open Shadow

theorem stackEnforces {m : Metering K}
    (close : (K.g.stage (K.ord 1).c).CanCloseColumns)
    (rules : K.g.SingleRules K.s) (sees : K.g.Sees K.s)
    (setup : K.g.XSetupRules K.s) (flies : m.Flies 1) :
    m.StackEnforces where
  stack o α ha := by
    have := setup.good α
    have := v.play
    refine flies _ _ ?_ ?_
    · exact {
        reach X := ⟨Record.Chart.toChart X⟩
        row p := ⟨(K.g.stage _).recordChart.step p, by rw [Record.Chart.base_step]; rfl⟩
        noBills h := h
        banner := ⟨_,Orders.setup_approvedBy _ _ _,
          fun c h => rules.banner o l c (ha _ h)⟩
        visible t := ⟨_,isCompact_empty,fun p _ => sees.xVisible p t⟩ }
    · obtain ⟨b⟩ := Stage.stripes close
      exact ⟨b.mill⟩

variable [K.s.Compactifies] [K.arena.Rich] [K.g.GraphRules]
  (rules : K.g.CurveRules K.s)
  (sees : K.g.SeesCurve K.s)
  (setup : K.g.SetupRules K.s)
include rules sees setup

theorem cEnforces {m : Metering K} (close : (K.g.stage (K.ord 1).c).CanCloseColumns)
    (flies : m.Flies 1) (r o) :
    m.Enforces (n := 1) (K.g.cSetup r K.s o) (K.g.board r true _).data := by
  have := setup.cGood r o
  have := v.play

  refine flies _ _ ?_ (Game.powerMill K.s v.op rules r true close)
  exact {
    reach X := ⟨K.g.hit X⟩
    row p := ⟨_,K.g.coeff_boardRow p⟩
    noBills h := h
    banner := ⟨_,Orders.setup_approvedBy _ _ _,rules.banner o l r⟩
    visible t := ⟨_,isCompact_empty,fun p _ => sees.yVisible r true p t⟩ }

variable [HaveComponent k]

theorem powerEnforces {m : Metering K} (r o P)
    (close : (K.g.stage (K.ord P.n).c).CanCloseColumns)
    (flies : m.Flies P.n) :
    m.Enforces (n := P.n) (K.g.powerSetup r K.s o P) (K.g.board r true _).data := by
  have := setup.powerGood r o P
  have := v.play
  refine flies _ _ ?_ (Game.powerMill K.s v.op rules r true close)
  refine {
    reach X := ⟨K.g.hit X⟩
    row p := ⟨_,K.g.coeff_boardRow p⟩
    noBills h := h
    banner := ⟨_,Orders.setup_approvedBy _ _ _,rules.banner_power o l r _⟩
    visible := ?_ }
  intro t
  let C (q : PairIdx P.n) : Set K.G.Z := (t (.graph q)).val
  refine ⟨⋃ q, C q, isCompact_iUnion (fun q => (t (.graph q)).val.isCompact), fun p hp =>
    sees.powerVisible r true P (fun q h => hp q.i q.j q.lt.ne (Set.mem_iUnion.mpr ⟨q,h⟩))⟩

theorem curveEnforces {m : Metering K}
    (close : ∀ n, 0 < n → (K.g.stage (K.ord n).c).CanCloseColumns)
    (flies : ∀ n, 0 < n → m.Flies n) : m.CurveEnforces where
  toStackEnforces := stackEnforces l v (close 1 Nat.one_pos) rules.toSingleRules
    sees.toSees setup.toXSetupRules (flies 1 Nat.one_pos)
  curve := cEnforces l v rules sees setup (close 1 Nat.one_pos) (flies 1 Nat.one_pos)
  power r o P := powerEnforces l v rules sees setup r o P (close _ P.pos) (flies _ P.pos)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
