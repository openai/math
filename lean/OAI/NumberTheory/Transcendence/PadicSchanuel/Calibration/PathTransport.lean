module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkings
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.PermutationRepresentations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogShape

/-!
# Archimedean and finite-place transport along a torus path

The archimedean comparison records the initial and final marking
corrections. At a finite place the arc realization factors through the
common realization, a permutation, and a final adapted operator.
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
variable (v : PermutationRepresentation s L r.shape) (w : WidthProfile)

/-- Correction for polylog frame at end of trip. -/
def offset (arc : Bool) (i : s.f.I) : ThetaLimit n → MatrixModels.R L (s.band i) :=
  let U := Finset.univ.erase ThetaLimit.v
  mask (if arc then U.erase ThetaLimit.w else U) (l.shade arc i)

lemma offset_x (i j) : l.offset true i (.x j) = 0 := by
  unfold offset mask
  simp [shade_x]

/-- Final marking relabel. -/
def final (arc : Bool) (i : s.f.I) :=
  r.shape.twist (l.χ i) (l.offset arc i)

/-- Common → arc relabel on loc side (before W). -/
def switch (α : (P.job d).P) (i : s.f.I) :=
  r.shape.trans (l.shift α i)

/-- Switching as a permitted command. -/
def flip (α : (P.job d).P) : MetricComparison.PairedOperator s.f (v.productRack w) :=
  MetricComparison.PairedOperator.perm _ _ (fun i b => v.prodAction w (s.f.n i) b (l.switch r α i))

lemma flip_arch (α i) :
    (l.flip r v w α).arch i = v.toEndomorphisms w i (l.switch r α i) := rfl

lemma flip_ok (α) : (l.charge α).permit.arc.ok (l.flip r v w α) := by
  obtain ⟨δ,hδ⟩ := l.adapt α
  refine (l.charge α).permit_arc_perm (fun m b tok =>
    v.prodAction w m b (r.shape.trans (δ m tok.1))) ?_
  exact hδ.mono fun i hi => hi.mono fun b hb =>
    congrArg (fun x => v.prodAction w (s.f.n i) b (r.shape.trans x)) hb.symm

end SimultaneousMarking

structure PathTransport (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
    {v : PermutationRepresentation s L r.shape} {w : WidthProfile} (g : TransportFamily v w) (α : (P.job d).P) where
  total : Bool → MetricComparison.PairedOperator s.f (v.productRack w)
  last : MetricComparison.PairedOperator s.f (v.productRack w)
  common_ok : (l.charge α).permit.same.ok (total false)
  arc_ok : (l.charge α).permit.arc.ok (total true)
  last_ok : (l.charge α).permit.arc.ok last
  arch (arc : Bool) (i) : (total arc).arch i =
    v.toEndomorphisms w i (l.final r arc i) * g.total arc i * (v.toEndomorphisms w i (r.shape.scale (l.χ i)⁻¹))⁻¹
  last_arch (i) : ∃ c : MatrixModels.R L (s.band i),
    last.arch i =
      v.toEndomorphisms w i (l.final r true i) * g.last i *
      v.toEndomorphisms w i (r.shape.trans (Pi.single ThetaLimit.w c)) * (v.toEndomorphisms w i (l.final r true i))⁻¹
  loc : (total true).EventuallyEqLocal (last * l.flip r v w α * total false)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
