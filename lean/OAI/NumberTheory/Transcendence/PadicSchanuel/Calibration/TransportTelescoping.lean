module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PathTransport

/-!
# Telescoping arithmetic transport along torus legs

Interior marking changes cancel in the product of legwise transports,
leaving the final archimedean and finite-place comparisons.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

namespace SimultaneousMarking

variable (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
variable {v : PermutationRepresentation s L r.shape} {w : WidthProfile} (g : TransportFamily v w) (α : (P.job d).P)

variable (v w) in
def label (arc : Bool) (i) (U) :=
  v.toEndomorphisms w i (r.shape.twist (l.χ i) (mask U (l.shade arc i)))

variable (v w) in
lemma label_empty (arc i) :
    l.label r v w arc i ∅ = v.toEndomorphisms w i (r.shape.scale (l.χ i)⁻¹) := by
  unfold label
  rw [show mask ∅ (l.shade arc i) = 0 from funext fun _ => by simp [mask],
    Polylogarithm.Shape.twist, Polylogarithm.Shape.trans_zero, mul_one]

def ride (arc : Bool) (i) (e : PathStep (ThetaLimit n)) : v.endomorphisms w i :=
  l.label r v w arc i (e.dst .v .w) * g.leg arc i e *
    (l.label r v w arc i (e.src .v))⁻¹

variable (v w)
def swift (i : s.f.I) (b : ℕ) (U) :=
  evalGL b (v.toEndomorphisms w i (r.shape.trans (mask U (l.shift α i))))

lemma swift_empty (i b) : l.swift r v w α i b ∅ = 1 := by
  unfold swift
  rw [show mask ∅ (l.shift α i) = 0 from funext fun _ => by simp [mask],
    Polylogarithm.Shape.trans_zero, map_one, map_one]

local notation "dstV" => (Finset.univ.erase (ThetaLimit.v (n := n)))

lemma swift_end (i b) : l.swift r v w α i b dstV = (l.flip r v w α).loc i b := by
  unfold swift
  have : mask dstV (l.shift α i) = l.shift α i := by
    funext q
    by_cases h : q = .v
    · simp [h, mask, l.shift_support _ _ .v (by simp)]
    · simp [mask, h]
  rw [this]
  rfl

variable {v w}

lemma label_last (i) :
    l.label r v w true i dstV =
      v.toEndomorphisms w i (l.final r true i) *
      v.toEndomorphisms w i (r.shape.trans (Pi.single ThetaLimit.w (l.shade true i .w))) := by
  have h : mask dstV (l.shade true i) =
      l.offset true i + Pi.single ThetaLimit.w (l.shade true i .w) := by
    funext q
    by_cases h : q = .w <;> simp [mask, offset, h]
  unfold label final
  rw [h, ← map_mul, Polylogarithm.Shape.twist, Polylogarithm.Shape.trans_add, ← mul_assoc]
  rfl

lemma passage
    (c : Bool → PathStep (ThetaLimit n) → MetricComparison.PairedOperator s.f (v.productRack w))
    (ok : ∀ arc e, PathStep.Allowed arc e →
      (if arc then (l.charge α).permit.arc else (l.charge α).permit.same).ok (c arc e))
    (arch : ∀ arc e i, (c arc e).arch i = l.ride r g arc i e)
    (loc : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ e, e ≠ .w →
      (c true e).loc i b * l.swift r v w α i b (e.src .v) =
      l.swift r v w α i b (e.dst .v .w) * (c false e).loc i b) :
    Nonempty (PathTransport l r g α) := by
  have okv (arc : Bool) :
      (if arc then (l.charge α).permit.arc else (l.charge α).permit.same).ok (prefixProduct (c arc)) :=
    let scope := if arc then (l.charge α).permit.arc else (l.charge α).permit.same
    prefixProduct_mem scope.ok scope.one (fun _ _ => scope.mul) _ (fun _ h => ok _ _ (fun h' => absurd h' h))
  have okl : (l.charge α).permit.arc.ok (c true .w) := ok _ _ (fun _ => rfl)
  refine ⟨⟨fun arc => if arc then c true .w * prefixProduct (c arc) else prefixProduct (c arc),
    c true .w, okv false, (l.charge α).permit.arc.mul okl (okv true), okl, ?_, ?_, ?_⟩⟩
  · intro arc i
    refine eq_mul_inv_iff_mul_eq.mpr ?_
    have ha : (prefixProduct (c arc)).arch i * v.toEndomorphisms w i (r.shape.scale (l.χ i)⁻¹) =
        l.label r v w arc i dstV * g.prefixTransport arc i := by
      rewrite [← label_empty l r v w arc,
        map_prefixProduct (fun t : MetricComparison.PairedOperator s.f (v.productRack w) => t.arch i) rfl (fun _ _ => rfl)]
      refine telescope_prefixProduct (Q := ThetaLimit n) .v .w (g.leg arc i) (fun e => (c arc e).arch i)
        (l.label r v w arc i) (fun e _ => ?_)
      rw [arch, ride, inv_mul_cancel_right]
    cases arc
    · exact ha
    · change (c true .w).arch i * (prefixProduct (c true)).arch i * _ =
        v.toEndomorphisms w i (l.final r true i) * (g.last i * g.prefixTransport true i)
      rewrite [mul_assoc, ha, arch, ride, ← mul_assoc, PathStep.src, inv_mul_cancel_right, mul_assoc]
      rfl
  · intro i
    use -l.shade true i .w
    rw [arch, ride, PathStep.src, l.label_last,
      mul_inv_rev, ← mul_assoc,
      Pi.single_neg, Polylogarithm.Shape.trans_neg, map_inv]
    rfl
  · filter_upwards [loc] with i hi
    filter_upwards [hi] with b hb
    have hl : (prefixProduct (c true)).loc i b = (l.flip r v w α).loc i b * (prefixProduct (c false)).loc i b := by
      rewrite [← swift_end, ← mul_one ((prefixProduct (c true)).loc i b), ← swift_empty l r v w α i b]
      rewrite [map_prefixProduct (fun t : MetricComparison.PairedOperator s.f (v.productRack w) => t.loc i b) rfl (fun _ _ => rfl)]
      rewrite [map_prefixProduct (fun t : MetricComparison.PairedOperator s.f (v.productRack w) => t.loc i b) rfl (fun _ _ => rfl)]
      exact telescope_prefixProduct (Q := ThetaLimit n) .v .w (fun e => (c false e).loc i b) (fun e => (c true e).loc i b)
        (l.swift r v w α i b) hb
    simp only [↓reduceIte, Bool.false_eq_true, MetricComparison.PairedOperator.loc_mul, mul_assoc, hl]

end SimultaneousMarking
end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
