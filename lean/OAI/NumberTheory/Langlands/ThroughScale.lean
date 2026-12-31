module

public import OAI.NumberTheory.Langlands.DepthScale
public import OAI.NumberTheory.Langlands.Wires.ThroughDefs

/-!
# Change of width unit for wires

Positive real factor. Uses a synonym at module-category level (definitionally
the *same* category, but change of length and depth instances).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section

variable (C : Ac) {a : ℝ} (ha : 0 < a)

/-- Synonym for a category to be used with changed depth/length instances.
Definitionally the same. -/
def Ac.bump {a : ℝ} (_ha : 0 < a) : Ac := C

variable [Abel C]

instance : Abel (C.bump ha) := ‹Abel C›

instance [Measured C] : Measured (C.bump ha) := Measured.unitScale C ha

instance [Depths C] : Depths (C.bump ha) := Depths.scale C ha

instance [Tau C] : Tau (C.bump ha) := Tau.scale C ha

instance [TauDepth C] : TauDepth (C.bump ha) := TauDepth.scale C ha

theorem len_bump [Measured C] (X : C.bump ha) : len (C.bump ha) X = len C X / a := rfl

theorem profile_bump [Depths C] [Measured C] (X : C.bump ha) (t : ℝ) :
    (len (C.bump ha)).profile X t = (len C).profile X (a * t) :=
  (len C).unitScale_profile ha X t

end

namespace Wires

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable (W : Wires N C) {a : ℝ} (ha : 0 < a)

def scaleCore : Wires N (C.bump ha) where
  rank := W.rank
  eval d := W.eval (a * d)
  down h := W.down (mul_le_mul_of_nonneg_left h ha.le)
  down_refl _ := W.down_refl _
  down_seq _ _ := W.down_seq _ _
  down_nat _ := W.down_nat _
  down_epic _ := W.down_epic _
  down_ker _ := W.down_ker _
  len_eval d X := by
    change len C (W.eval (a * d) X) / a = max d 0 * W.rank X
    rw [W.len_eval, div_eq_iff ha.ne', mul_comm _ a, ← mul_assoc, mul_max_of_nonneg _ _ ha.le,
      mul_zero]
  balanced := (len C).unitScale_balanced ha W.balanced

/-- Scale a system of wires, replacing width `d` by width `a * d`.
For purposes of definitional equality: same rank. The evaluation and
down-map comparisons involve semireducible type conversions (`Ac.bump`). -/
@[instance_reducible] def scale : Wires N (C.bump ha) :=
  { W.scaleCore ha with rank := W.rank }

variable {X Y Z : N}

/-- Send a matrix to the scaled system. -/
def scaleMat (f : W.Mat X Y) : (W.scale ha).Mat X Y :=
  (W.scale ha).mkMat (fun d => W.coeff f (a * d))
    fun _ _ h => W.coeff_down f (mul_le_mul_of_nonneg_left h ha.le)

theorem coeff_scaleMat (f : W.Mat X Y) (d : ℝ) :
    (W.scale ha).coeff (W.scaleMat ha f) d = W.coeff f (a * d) := rfl

@[simp] theorem scaleMat_aid (X : N) :
    W.scaleMat ha (aid (W.wire X)) = aid ((W.scale ha).wire X) := rfl

@[simp] theorem scaleMat_seq (f : W.Mat X Y) (g : W.Mat Y Z) :
    W.scaleMat ha (f ≫ₐ g) = W.scaleMat ha f ≫ₐ W.scaleMat ha g := rfl

@[simp] theorem scaleMat_add (f g : W.Mat X Y) :
    W.scaleMat ha (f + g) = W.scaleMat ha f + W.scaleMat ha g := rfl

@[simp] theorem scaleMat_wire (f : Mor X Y) :
    W.scaleMat ha (W.wire.map f) = (W.scale ha).wire.map f := rfl

theorem scaleMat_bijective : Function.Bijective (W.scaleMat ha (X := X) (Y := Y)) := by
  have hs : Function.Surjective (fun d => a * d) := (OrderIso.mulLeft₀ a ha).surjective
  constructor
  · intro f g h
    refine W.coeff_ext fun d => ?_
    obtain ⟨d, rfl⟩ := hs d
    exact congrArg (fun z => (W.scale ha).coeff z d) h
  · intro f
    let p := Equiv.piCongrLeft (fun d => Mor (W.eval d X) (W.eval d Y))
      (OrderIso.mulLeft₀ a ha).toEquiv
    obtain ⟨g, hg⟩ := p.symm.surjective ((W.scale ha).coeff f)
    have h (d : ℝ) : g (a * d) = (W.scale ha).coeff f d := congrFun hg d
    refine ⟨W.mkMat g ?_, (W.scale ha).coeff_ext h⟩
    intro d e he
    obtain ⟨d, rfl⟩ := hs d
    obtain ⟨e, rfl⟩ := hs e
    rw [h d, h e]
    exact (W.scale ha).coeff_down f ((mul_le_mul_iff_right₀ ha).mp he)

instance [W.Rich] : (W.scale ha).Rich where
  has_rank := W.has_rank
  cover A := by
    obtain ⟨d, h⟩ := W.cover A
    have hs : Function.Surjective (fun d => a * d) := (OrderIso.mulLeft₀ a ha).surjective
    obtain ⟨d, rfl⟩ := hs d
    exact ⟨d, h⟩
  mds_sub X Y d S := by
    obtain ⟨f, h⟩ := W.mds_sub X Y (fun i => a * d i) S
    refine ⟨W.scaleMat ha f, fun i t => ?_⟩
    rw [profile_bump, profile_bump]
    exact h i (a * t)
  mds_quot X Y d S := by
    obtain ⟨f, h⟩ := W.mds_quot X Y (fun i => a * d i) S
    refine ⟨W.scaleMat ha f, fun i t => ?_⟩
    rw [profile_bump, profile_bump]
    exact h i (a * t)

end Wires
end OAI.NumberTheory.Langlands
