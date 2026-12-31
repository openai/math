module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valued.Seal
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler

/-! # Valuing a seal -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio
open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L L' : Lab ι} {U : Studio ι} {Y : Mint U.heart}

private theorem euler_eq {A : L.Venue} {B : L'.Venue} {d d'}
    (a : A.P.Bench d) (b : B.P.Bench d')
    (h : L.tube ⊆ L'.tube) (f : A.C ⟶ B.C)
    (s : ∀ z ∈ L.tube, f.Shows (A.P.price z) (B.P.price z) 1)
    (X) : A.P.χ X = B.P.χ (f.obj X) := by
  apply L.ext_on_tube
  intro z hz
  rw [← a.charge hz, ← b.charge (h hz)]
  exact ((DMap.shows_one.mp (s _ hz)).charge X).symm

theorem Valid.valued [CanvasLaw] {d} (v : U.Valid L d) (y : Y.Good 1) (m) :
    U.Valued L m Y d where
  valid := v
  good := y
  bench := v.bench m
  priced := v.priced y
  spec := (v.look m y).spec (v.ready.spec m)
  packet X := by
    rw [euler_eq (v.bench m) (v.priced y).bench v.inside (U.look Y L m)
      (fun _ h => (v.look m y).shows h) X]
    exact (v.priced y).represents _
  expand S k := S.earned k v y
  show_enter S _ le _ h := (S.transfer _ v y le).1.shows h
  euler S _ le := euler_eq (v.bench m) (S.bench _ v y) v.inside _ (fun _ h =>
    (S.transfer _ v y le).1.shows h)
  sea S k X := by
    rw [euler_eq (S.bench k v y) (v.priced y).bench Set.Subset.rfl (S.see k)
      (fun _ h => ((S.ready v y).see k).shows h) X]
    exact (v.priced y).represents _

end OAI.NumberTheory.Langlands.LatticeModifications.Studio
