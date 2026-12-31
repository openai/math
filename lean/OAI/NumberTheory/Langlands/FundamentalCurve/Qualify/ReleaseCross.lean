module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore

/-!
# Crossing in a Valise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {R : Arith} {A B C X : R.C}

def foldMap (A : R.C) (f : Mor (B ⊗ₒ X) (C ⊗ₒ X)) :
    Mor ((A ⊗ₒ B) ⊗ₒ X) ((A ⊗ₒ C) ⊗ₒ X) :=
  (tAssoc ..).hom ≫ₐ A ◁ₐ f ≫ₐ (tAssoc ..).inv

theorem fold_iff (f : Mor (B ⊗ₒ X) (C ⊗ₒ X))
    (V : Sb ((A ⊗ₒ B) ⊗ₒ X)) (W : Sb ((A ⊗ₒ C) ⊗ₒ X)) :
    (A ◁ₐ f).push ((tAssoc ..).hom.push V) = (tAssoc ..).hom.push W ↔
      (foldMap A f).push V = W := by
  rw [foldMap, Mor.seq_push, Mor.seq_push]
  constructor
  · intro h
    rw [h, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  · rintro rfl
    rw [← Mor.seq_push (tAssoc ..).inv, IsoA.inv_hom, Mor.aid_push]

open Valise

variable {κ} (l : Loop R κ)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable [R.NeutralTensor]

theorem loop_cross {A C : R.N} {Y : NC A} {j : ℕ → SeedJet t C} {k : l.ι → SeedJet t C}
    (link : ∀ Z, l.link (out t C Z A) (fun n => (j n).jet Z Y) (fun i => (k i).jet Z Y))
    {p I J w x y} [(P.spec p).Good]
    (h : ∀ n, Crossed (j n) Y p I J w x y) :
    ∀ᶠ i in l.F, Crossed (k i) Y p I J w x y := by
  let A' := (R.ofN (A ⊗ₒ C)).obj
  let f : Mor ((t.S I w).obj ⊗ₒ (P.place p).window x y)
      ((t.S J w).obj ⊗ₒ (P.place p).window x y) := t.cross p I J w x y
  have eq := l.window (link (I,w)) (link (J,w)) (P.spec p) x y (foldMap A' f)
    (fun n => (fold_iff f _ _).mp (h n))
  exact eq.mono fun _ e => (fold_iff f _ _).mpr e

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
