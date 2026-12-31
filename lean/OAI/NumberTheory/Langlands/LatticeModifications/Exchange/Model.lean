module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Forge
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Center
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Twirl

/-!
# Exchange model algebra

Completes the ModelKit. Solve both pilot systems (one by reversed
path), then complete by regular sequence.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open AG
open _root_.WittVector (constantCoeff teichmuller)
open Gauge (matrix)
open Step

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
variable {n : ℕ} {E : Type} {x y : Step n E} {T : Tile p R}
variable {g : Gauge n E (WittVector p R)} {u v : R} {B : Subring (WittVector p R)}

local notation "W" => WittVector p R
local notation "c₀" => constantCoeff
local notation "τ" => teichmuller p

section
omit [ZeroCast R p] [PerfectRing R p]

lemma Tile.Toned.twirl (tone : T.Toned B) : T.twirl.Toned B := by
  refine ⟨tone.ea, tone.eg, ?_, tone.teich, tone.tail, tone.prune⟩
  intro z hz
  change z.val = T.eg - T.ea at hz
  have h := tone.gap (-z) (by rw [Units.val_neg, hz, neg_sub])
  simpa using B.neg_mem h

end

lemma solution_of_ready (hx : x.rank = 1) (hy : y.rank = 1) (good : T.Good)
    (mul : T.t = u * v) (forth : Ready x y T g u v)
    (backwards : Ready y.rev x.rev T.twirl g⁻¹ u v) :
    ∃ d, Solution x y T g u v d := by
  obtain ⟨B, tone, ctrl, least⟩ := least_toned T g
  obtain ⟨G, rfl⟩ := ctrl.restrict
  obtain ⟨γ, α, reg, hg, ha⟩ := tone.tags good
  obtain ⟨a, forth, det, read⟩ := forge hy tone good mul reg hg ha G forth
  rw [← map_inv] at backwards
  obtain ⟨c, backwards, det', -⟩ :=
    forge (y := x.rev) hx tone.twirl good.twirl mul reg.symm ha hg G⁻¹ backwards
  obtain ⟨b, valid⟩ := complete_half reg (c := c⁻¹) forth (by rwa [inv_inv])
  refine ⟨(Square.mk G a b c⁻¹).map B.subtype, rfl, ?_, read _ _, ?_, ?_, ?_⟩
  · have h := valid.map B.subtype
    rwa [hg, ha] at h
  · exact fun e => map_det_one _ _ (det e)
  · exact fun e => map_det_one _ _ (det_inv_one _ _ (det' e))
  · intro B' tone' ctrl'
    have le := least B' tone' ctrl'
    exact ⟨.of_map le _, .of_map le _, .of_map le _⟩

theorem localSolve : LocalSolve := by
  intro p n E R _ _ _ _ x y hx hy T good g u v chart I prime ht
  obtain ⟨a, ha, forth⟩ := local_ready good chart prime ht
  obtain ⟨b, hb, backwards⟩ := local_ready good.twirl (chart.twirl hx hy) prime ht
  refine ⟨a * b, prime.mul_notMem ha hb, ?_⟩
  intro S _ _ _ f hf good'
  rw [map_mul] at hf
  apply solution_of_ready hx hy good' (chart.map f).mul (forth f (isUnit_of_mul_isUnit_left hf))
  rw [← map_inv]
  exact backwards f (isUnit_of_mul_isUnit_right hf)

public theorem modelKit : ModelKit where
  standard := standard_regular
  pairReg good := good.pairReg
  invariant := invariant
  solve := localSolve
  universal := universal
  paint := existsPaint
  compatible := compatiblePaint

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
