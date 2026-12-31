module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.GridReel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader

/-!
# Matching raw optics
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {T : Type} [SmallCategory T]

def Cue (P : Projector x y b) (t : Stamp x.M) (u : Stamp y.M) : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ a : (P.scope.foot i h).lens.Pkt Grade,
    a.left = t.batch i ∧ ∀ᶠ j in (b.over i).f, a.right j = u.batch j

def Cut (P : Projector x y b) (r : Reel x.M T) (s : Reel y.M T) : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, Match (P.scope.foot i h).grade (r.frame i (x.v.mask i))
    (fun j => s.frame j (y.v.mask j))

theorem sync {t : Stamp x.M} {u : Stamp y.M} {r : Reel x.M T} {s : Reel y.M T}
    (cue : P.Cue t u) (cut : P.Cut r s) (a c) :
    P.Sync (eff := e) ⟨t.batch,r,a⟩ ⟨u.batch,s,c⟩ :=
  (cue.and cut).mono fun _ v h => ⟨v.1 h,v.2 h⟩

variable {σ : Type} {d : σ → ℕ}

def Grid (P : Projector x y b) (r : Atlas x.M d) (s : Atlas y.M d) : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, Atlas.Matched (P.scope.foot i h).grade (r.frame i (x.v.mask i))
    (fun j => s.frame j (y.v.mask j))

theorem Grid.cut [Finite σ] {r : Atlas x.M d} {s : Atlas y.M d}
    (g : P.Grid r s) : P.Cut r.reel s.reel :=
  g.mono fun _ v h => (v h).reel

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
