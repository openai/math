module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Lifts

/-! # Nesting on a quiet Ward -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

variable {b} {d : ℕ}

lemma nest_of_quiet [BookLaw] [Price.InitialAPI]
    (h : Q.Healthy)
    (free : b.sun.Free b.merger)
    (bench : b.merger.P.Bench d)
    (quiet : ∀ z : Q.ι → ℂ, Q.width z = 0 → free.wing.P.Quiet z)
    (complete : ∀ z ∈ Q.cone.tube, (free.wing.P.price z).Complete) :
    ∃ p, b.Nest p := by
  choose! lift hl e using fun w (hw : w ∈ (orthant σ).tube) => interior_lift h hw
  have ww := free.bench bench
  refine ⟨fun w => free.wing.P.price (lift w), fun _ hw => complete _ (hl _ hw), ?_, ?_⟩
  · intro z hz
    have w := interior_width h hz
    refine ⟨w, ?_⟩
    rw [Chart.Quiet.price (quiet _ (by rw [map_sub, e _ w, sub_self])) ww (hl _ w) hz]
    apply Chart.Quotes.shows _ ww bench hz hz
    exact free.leg bench (Q.cone.tube_subset_ctube hz)
  · intro s w hw
    apply Chart.Quotes.shows _ ww s.paid.target.mix.bench (hl w hw) hw
    have wc := (orthant σ).tube_subset_ctube hw
    have old := h.valid.safe.maps_closed wc
    have comp := (free.leg bench old).comp (s.paid.leg wc)
    rw [one_mul] at comp
    refine ⟨comp.pos, fun X => ?_⟩
    rw [Chart.Quiet.fare (quiet _ (by rw [map_sub,width_old h,e w hw,sub_self]))
      ww (Q.cone.tube_subset_ctube (hl w hw)) old]
    exact comp.fare X

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
