module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
import all OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ProperFlags
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Hodge filtrations by cohomology truncation

For a smooth projective cell, the naïve and holomorphic truncation maps are
injective and their images describe the de Rham and Betti Hodge filtrations.
Holomorphic truncation over an arbitrary complex point follows by base change.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open AlgebraicGeometry CategoryTheory Cell Geo

namespace SmoothProjectiveCell

lemma baseChange {S T : Scheme.{0}} {X : Cell (SFT T)} (h : SmoothProjectiveCell X)
    (u : S ⟶ T) : SmoothProjectiveCell (X.bch u) :=
  ⟨fun j => MorphismProperty.of_isPullback ((X.X j).cart _).pb (h.smooth j),
   fun j => MorphismProperty.of_isPullback ((X.X j).cart _).pb (h.projective j)⟩

open ZArrow
local notation "oF" => SnPair.openF (Sp ℂ)

open DiffSpace

attribute [local implicit_reducible] SnPair.openF

variable [HodgeComparison]
local notation "idc" => RingHom.id ℂ

lemma naive_truncation {X : Cell (SchFT ℂ)} (h : SmoothProjectiveCell X) (i p : ℤ) :
    Function.Injective ((X.cohNat (Ninc ℂ p)).H i) ∧
    ∀ (x : X.HD i), x ∈ X.FD i p ↔
      ∃ y, X.fromN i ((X.cohNat (Ninc ℂ p)).H i y) = x := by
  refine ⟨?_, PeriodRelations.Marked.ProperFlow.memFD X ⟨h.smooth, h.projective⟩ p⟩
  obtain ⟨B, rfl, _⟩ := PeriodRelations.Marked.ProperFlow.lift_sn X ⟨h.smooth, h.projective⟩
  have square :
      (B.cohAlong oF (LogOpen ℂ)).comp (B.cohNat (Loginc ℂ p)) =
      (B.snCell.cohNat (Ninc ℂ p)).comp (B.cohAlong oF (logsOpen (derivedF p) ℂ)) := by
    rw [cohAlong_pre, cohAlong_post]
    exact congrArg _ (logsMap_open _)
  have surj := (B.qiso_cohAlong oF (a := logsOpen (derivedF p) ℂ)
    (fun _ => logsOpen_qiso_of_isIso _ _) i).surjective
  have inj := (B.qiso_cohAlong oF (a := logsOpen derived ℂ)
    (fun _ => logsOpen_qiso_of_isIso _ _) i).injective
  intro x y hxy
  obtain ⟨x, rfl⟩ := surj x
  obtain ⟨y, rfl⟩ := surj y
  rw [← Cx.square_H_apply square, ← Cx.square_H_apply square] at hxy
  rw [B.injective_cohNat_Loginc idc i p (inj hxy)]

lemma holomorphic_truncation {X : Cell (SchFT ℂ)} (h : SmoothProjectiveCell X) (i p : ℤ) :
    Function.Injective ((X.cohNat (Holinc idc p)).H i) ∧
    ∀ (x : X.HB (Sp.pt idc) ℂ i) {y} (_ : Cell.Zig x y),
      x ∈ X.F idc i p ↔
      ∃ u, (X.cohNat (Holinc idc p)).H i u = (X.cohNat (toHol idc)).H i y := by
  obtain ⟨B, rfl, hj⟩ := PeriodRelations.Marked.ProperFlow.lift_sn X ⟨h.smooth, h.projective⟩
  have sq :
      (B.cohAlong oF (LogHolOpen idc)).comp (B.cohNat (LogHolinc idc p)) =
      (B.snCell.cohNat (Holinc idc p)).comp (B.cohAlong oF (logHolOpen (derivedF p) idc)) := by
    rw [cohAlong_pre, cohAlong_post]
    exact congrArg _ (logHolMap_open _ _)
  have e := (B.qiso_cohAlong oF (a := logHolOpen (derivedF p) idc)
    (fun _ => logHolOpen_qiso_of_isIso _ _ _) i).surjective
  constructor
  · have e' := (B.qiso_cohAlong oF (a := logHolOpen derived idc)
      (fun _ => logHolOpen_qiso_of_isIso _ _ _) i).injective
    intro x y xy
    obtain ⟨x,rfl⟩ := e x
    obtain ⟨y,rfl⟩ := e y
    rw [← Cx.square_H_apply sq, ← Cx.square_H_apply sq] at xy
    rw [B.injective_cohNat_LogHolinc idc i p (e' xy)]
  intro x y z
  rw [sn_mem_F _ _ _ _ z]
  symm
  refine e.exists.trans (exists_congr fun w => ?_)
  rw [Cx.square_H_apply sq]

attribute [local irreducible]
  derived derivedF incF Cell.coh Cx.Hom.H

variable {R : Type} [CommRing R]

lemma holomorphic_truncation_at {X : Cell (SchFT R)} (h : SmoothProjectiveCell X) (s : R →+* ℂ) (i p : ℤ) :
    Function.Injective ((X.cohNat (Holinc s p)).H i) ∧
    ∀ (x : X.HB (Sp.pt s) ℂ i) {y} (_ : Cell.Zig x y),
      x ∈ CohomologyFiber.F X (Sp.pt s) i p ↔
      ∃ u, (X.cohNat (Holinc s p)).H i u = (X.cohNat (toHol s)).H i y := by
  let Y := X.bch (Sp.map s)
  let f : Y.Along X (Sp.map s) := X.bc _
  have hc : f.IsCart := X.isCart_bc _
  let a (t) := plottedBase t s idc s rfl
  have iso (t) : Function.Bijective ((f.pull (a t)).H i) :=
    hc.qiso_pull_of_bijective _ (fun j =>
      Cx.iso_bijective (asIso ((a t).toNatTrans.app (.op (X.X j))))) _
  have sq := f.pull_square (a (derivedF p)) (a derived)
    (Holinc s p) (Holinc idc p)
    (fun Z => congrArg (fun u => Cx.NatX.app u (.op Z)) (plottedMap_base s idc s rfl (incF p)).symm)
  obtain ⟨inj, mem⟩ := holomorphic_truncation (h.baseChange (Sp.map s)) i p
  constructor
  · intro x y xy
    apply (iso (derivedF p)).1
    apply inj
    rw [Cx.square_H_apply sq, Cx.square_H_apply sq, xy]
  intro x y z
  let t := SFT.anBC (Sp.map s) (CohomologyFiber.idpt_pt (Sp.pt s))
  have sq2 : (Y.cohNat (toHol idc)).comp (f.spacePull t (Betti.sheafTheory ℂ)) =
      (f.pull (a derived)).comp (X.cohNat (toHol s)) :=
    f.pull_square _ _ _ _ (fun Z => (toHol_base s idc s rfl Z).symm)
  refine (mem _ (z.along f t)).trans ?_
  refine (iso (derivedF p)).surjective.exists.trans (exists_congr fun u => ?_)
  rw [Cx.square_H_apply sq, Cx.square_H_apply sq2, (iso derived).injective.eq_iff]

end SmoothProjectiveCell
end OAI.NumberTheory.Transcendence.IteratedPeriods
