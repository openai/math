module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
public import OAI.NumberTheory.Langlands.Probe.Koszul
public import OAI.NumberTheory.Langlands.Cube.Total

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
A projective pencil in the tester, from an additive functor into packets.
-/

namespace Test

open Probe

variable {ι σ : Type} (S : Test ι)

/-- A pencil of unit rank satisfying coordinate Koszul relations. -/
structure Pencil [Finite σ] (d : σ → ℕ) (s : Lab.Stencil σ ι) where
  f : Line ℚ d ⥤ S.Packet
  [add : f.Additive]
  rank (x) : S.rank (f.obj (bundle d x)) = 1
  label (x) : S.label (f.obj (bundle d x)) = s.label x
  koszul (x i) {h : ℚ} (hh : 0 ≤ h) :
    S.null (Cube.tot (Probe.koszul d x i hh ⋙ f))

attribute [instance] Pencil.add

namespace Pencil

variable {S} [Finite σ] {d : σ → ℕ} {s : Lab.Stencil σ ι} (P : S.Pencil d s)

/-- The associated enhanced functor. -/
@[instance_reducible]
def view : Enh (cpx (Line ℚ d)) S.T :=
  S.q.comp (cpx.map P.f).enh

theorem isZero_koszul [RoofLaw] (x i) {h : ℚ} (hh : 0 ≤ h) :
    IsZero (P.view.ob (Cube.tot (Probe.koszul d x i hh))) := by
  change IsZero (S.q.ob ((cpx.map P.f).obj (Cube.tot (Probe.koszul d x i hh))))
  rw [Cube.map_tot]
  exact S.null_iff.mp (P.koszul x i hh)

end Pencil
end Test
end OAI.NumberTheory.Langlands.LatticeModifications
