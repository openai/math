module
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.DG.Control

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Leg.Boot
public import OAI.NumberTheory.Langlands.DG.Discrete

/-!
# Pointwise orthogonality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


variable {K D : DGCat.{0}} [Stable D]
variable {P : Cuts D.triCat} {p : ℝ}

lemma noNeg_low {X Y : D.triCat} (x : P.High p X) (y : P.Low (p+1) Y) :
    D.NoNeg X Y := by
  rw [D.noNeg_shift]
  intro n hn
  have l := P.low_mono ((P.low_shift_int n).mpr y) (show p+1+n ≤ p by
    have : (n : ℝ) ≤ (-1) := by exact_mod_cast Int.le_sub_one_of_lt hn
    linarith)
  exact ⟨fun f g => (P.orth x l f).trans (P.orth x l g).symm⟩

variable {X Y B : (K ⇉ D).Obj}

lemma toes_zero (h : K.Nonpos)
    (x : ∀ i, P.High p (X.ob i)) (y : ∀ i, P.Low p (Y.ob i)) (f : X ⟶ Y) : f = 0 := by
  apply (h.bijective X Y
    (fun i j => noNeg_low (x i) (P.low_mono (y j) (by linarith)))).1
  ext i
  exact (P.orth (x i) (y i) _).trans (P.orth (x i) (y i) _).symm

lemma toes_lift (h : K.Nonpos) (v : B ⟶ Y)
    (x : ∀ i, P.High p (X.ob i))
    (l : ∀ i {W : D.Obj} {g : Y.ob i ⟶ W}, D.triCat.tri (atV v i) g → P.Low p W) :
    Function.Bijective (fun m : X ⟶ B => m ≫ v) := by
  obtain ⟨Z,_,t⟩ := (K ⇉ D).triCat.cone v
  have z i := l i ((vert D i).exact t)
  constructor
  · obtain ⟨W,s⟩ := (K ⇉ D).triCat.exists_loop Z
    obtain ⟨_,t⟩ := t.rot' s
    exact fun _ _ => t.lift_ext (toes_zero h x
      (fun i => P.low_shift (s.map (vert D i).exact) (z i) (by linarith)))
  · exact fun _ => t.lift (toes_zero h x z _)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
