module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Canopy
public import OAI.NumberTheory.Langlands.BlochKato.World.Withdraw
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# Lantern interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

open Lab EN _root_.Filter _root_.Topology

variable {W} [HaveMarker] [Fam.BasicAPI] {S : Roll K}
  (H : W.Booth (C.surface S n)) (heat : Heat W.Ext) (d : PosReal)

/-- Per-width stage quote, replicated by k. -/
def lampPay (k : ℕ) : ℝ :=
  (H.kit heat).pay ⟨(b.lamp C S n).script.copies k,0⟩

/-- D1 continuity criterion. -/
def Lantern : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k : ℕ) (p : Mark.Place (rep k (b.lab n))),
      -- for every clip with good L² error
      let x := b.waves W heat d (b.flat p)
      let a := (repScale d k)⁻¹
      ∀ {L : b.Canopy W} {f R}, L.Covers x f R →
      (∀ i, dist (L i).point (x i) ≤ δ) →
      ∀ θ, R ≤ θ →
        H.Knit (L.pleat a θ) (L.blind.pleat a θ) ∧
        |b.lampPay H heat k - H.payout (L.pleat a θ) (L.blind.pleat a θ)| ≤ a^2 * ε

variable {b H heat d}

lemma tendsto_lampPay [Annuli.Pricer] [ReplicaAPI]
    (hb : b.Valid) (hp : (H.kit heat).engine.Pays d) :
    Tendsto (fun k => repScale d k ^ 2 * b.lampPay H heat k) UFrame.omega.f
      (𝓝 (((H.kit heat).engine.repl d).pay ⟨(b.lamp C S n).script,0⟩)) :=
  hp ⟨(b.lamp C S n).script,0⟩ (hb.lamp_good C S n).valid
    (v := fun _ => 0) (fun _ _ => repTo_zero ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
