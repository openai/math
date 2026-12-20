module
-- OAI.NumberTheory.EllipticRank: Adapt to new clock; remove unused Shows interface.

public import OAI.NumberTheory.RankCircuits.Ramp.Start

/-!
Temperature-threshold disclosures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {I P B X Y : Obj.{0}}

@[internal] def screen (f : I ⟶ᵢ ℝˢ) : ℕˢ ⟶ᵢ IPred I :=
  ★[t:=stamp](fun n j => t n ≤ f j)

@[internal] def screenCost [HFinite I] (B : Obj.{0}) (f g : I ⟶ᵢ ℝˢ) : ℝˢ :=
  hsum fun j => (temp (f j) - temp (g j)) ^ 2 * info B

theorem screen_iff (x : P ⟶ᵢ I ⟶ᵢ B) (f : I ⟶ᵢ ℝˢ)
    (n : ℕˢ) (p q : P) :
    face x (screen f n) p = face x (screen f n) q ↔
      ∀ j, stamp n ≤ f j → x p j = x q j := by
  standardize
  exact ⟨fun h j e => congrFun h ⟨j,e⟩,fun h => funext fun j => h j j.prop⟩

theorem same_screen {x : P ⟶ᵢ I ⟶ᵢ B} {f : I ⟶ᵢ ℝˢ}
    {n : ℕˢ} {z : P ⟶ᵢ X}
    (h : ∀ p q : P, z p = z q ↔ ∀ j, stamp n ≤ f j → x p j = x q j) :
    hSame z (face x (screen f n)) := by
  simp only [hSame_iff,hFactors_iff,screen_iff]
  exact ⟨fun p q => (h p q).mpr,fun p q => (h p q).mp⟩

section splice
variable {J : Obj.{0}} {E : EC.Env}

@[internal] def zipIndex (I J : Obj.{0}) : Obj := ★(I ⊕ J)

instance [f : HFinite I] [g : HFinite J] : HFinite (zipIndex I J) := by
  standardize with f g; infer_instance

@[internal] def splice (x : P ⟶ᵢ I ⟶ᵢ B) (y : P ⟶ᵢ J ⟶ᵢ B) :
    P ⟶ᵢ zipIndex I J ⟶ᵢ B :=
  ★(fun p => Sum.elim (x p) (y p))

@[internal] def spliceVal (f : I ⟶ᵢ B) (g : J ⟶ᵢ B) :
    zipIndex I J ⟶ᵢ B := ★(Sum.elim f g)

variable {x : Packet E ⟶ᵢ I ⟶ᵢ B} {y : Packet E ⟶ᵢ J ⟶ᵢ B}

theorem splice_uniform [fi : HFinite I] [fj : HFinite J] [fb : HFinite B] [nb : Nonempty B]
    (a : hUniform x) (b : hUniform y) (h : hIndep x y) :
    hUniform (splice x y) := by
  standardize with fi fj fb nb a b h
  exact (h.uniform_pair a b).comp
    (Uniform.equiv (Equiv.sumArrowEquivProdArrow ..).symm)

theorem splice_cost [fi : HFinite I] [fj : HFinite J]
    (f f' : I ⟶ᵢ ℝˢ) (g g' : J ⟶ᵢ ℝˢ) :
    screenCost B (spliceVal f g) (spliceVal f' g') =
      screenCost B f f' + screenCost B g g' := by
  standardize with fi fj
  let := Fintype.ofFinite I; let := Fintype.ofFinite J
  simp only [FMeasure.eval_count]
  rw [show Fintype.ofFinite (I ⊕ J) = (inferInstance : Fintype (I ⊕ J)) from Subsingleton.elim ..,
    Fintype.sum_sum_type]
  rfl

end splice

end OAI.NumberTheory.RankCircuits.Ramp
