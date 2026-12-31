module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Garage
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent

/-! Coefficient action on external spectators -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open CategoryTheory.Langlands

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A
local notation "S" => e.z.act
local notation "Δ" => U.rankedDiagT f.H

variable {X Y Z : (U.ranked (fun _ => f.W.C)).cat}

/-- Modeling a coefficient observation as a passive wire. -/
structure Window (X : (Q).cat) where
  x : f.A U
  slot : IsoA X (F x)

lemma window (X) : Nonempty (Window e X) := by
  obtain ⟨x,⟨i⟩⟩ := e.toEcho.stock.essSurj X
  exact ⟨⟨x,i.symm⟩⟩

namespace Window
variable {e} (w : Window e X)

def view : AI ((S).left X) ((tLeft w.x).seq (F)) where
  app a := ((S).iso w.slot (IsoA.refl a)).trans (e.q.zip ..)
  natural {a b} g := by
    change (S).map _ g ≫ₐ (S).map _ (aid b) ≫ₐ _ =
      ((S).map _ (aid a) ≫ₐ _) ≫ₐ (F).map (w.x ◁ₐ g)
    rw [Mor.seq_assoc,e.q.zip_left,← raₐ% (S).map_seq,← raₐ% (S).map_seq]
    simp

def add (a : f.A U) : Window e (S X a) :=
  ⟨w.x ⊗ₒ a,w.view.app a⟩
end Window

lemma measured : (S).IsMeasured where
  right_exact a := (e.z.scales a).exact
  len_mul X a := ((e.z.scales a).len_mul X).trans (mul_comm ..)
  left_exact X := ((TensorExact.tLeft_exact _).seq e.toEcho.scales.exact).of_iso
    (window e X).some.view.symm

abbrev outside := (S).restrict (Δ)

lemma coherent_outside : (outside e).Coherent := e.z.coherent.restrict _

lemma measured_outside : (outside e).IsMeasured where
  left_exact X := (U.rankedDiag_scales _).exact.seq ((measured e).left_exact X)
  right_exact a := by
    have i : AI ((outside e).right a) ((S).right (Δ a)) :=
      ⟨fun _ => IsoA.refl _, fun {X Y} g => by
        change (S).map g ((Δ).map (aid a)) ≫ₐ aid _ = aid _ ≫ₐ (S).map g (aid _)
        simp⟩
    exact ((measured e).right_exact _).of_iso i.symm
  len_mul X a := ((measured e).len_mul X (Δ a)).trans
    (congrArg _ ((U.rankedDiag_scales _).len_eq a))

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
