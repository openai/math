module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Mooring
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Tollway

/-!
# Spot a tuned desk at bounded rank
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)}
  {a : Airspace s} {k : Mask S}

namespace Desk
variable [Roofs]
  {hΩ : Ω.Nonempty} {P : Dome (l.imprint hΩ) a.fan}
  (q : a.Desk P) (n : ℕ)

attribute [local instance] imprintAction duoAction doubledAction

abbrev Neon (k) (gap ε μ K H : ℝ) (L : a.ScopeGlass Ω) :=
  q.Dial n 1 ε gap μ ∧
    L.Alert (q.port n k) Poster.area a.shape.duo.dim K H 1 ε μ

variable {q n} [RadialRoofs] [HaveLandings]

lemma spot {cost} (tr : q.Trades n k cost) (sub : ↑k ⊆ Ω)
    (b : a.Beacon P n)
    {good : a.ScopeGlass Ω → Prop} (align : a.CanAlign hΩ k good)
    {ε H : ℝ} (pe : 0 < ε) (nn : 0 ≤ H) (gap K) :
    ∃ L μ, good L ∧ q.Neon n k gap ε μ K H L := by
  obtain ⟨μ,dial⟩ := q.dial b one_pos pe gap
  obtain ⟨tests,r,u,done⟩ := align
  have loop : (q.port n k).Looped Poster.area
      (fun b => (ticketed l Ω k).Pure (tests b.x) b.toPacket) a.shape.duo.dim :=
    (HaveLandings.ticketed_tame l hΩ k sub).looped (one_smul _)
      (Sampling.Booth.OpenForSale.sellable tr) u
  obtain ⟨L,le,ready,alert⟩ := loop.spot nn pe dial.rate K 1 r
  exact ⟨L,μ,done L le ⟨ready.honest _,ready.good _,ready.sel _⟩,dial,alert⟩

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
