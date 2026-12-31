module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Normal remainder along the fee direction
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia
open MvPolynomial

variable {α : Type} (p : Regalia α)
  {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

private abbrev U (α : Type) := MvPolynomial (Option α) ℚ
private abbrev xs : α → U α := X ∘ some

private lemma fee :
    X none ∣ p.normal xs 0 - p.normal xs (X none) := by
  let I := Ideal.span {X (R:=ℚ) (σ:=Option α) none}
  let f : U α →+* (U α ⧸ I) := Ideal.Quotient.mk I
  have k : f (X none) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change f _ = 0
  rw [map_sub,p.map_normal,p.map_normal,k,map_zero,sub_self]

def remainder : Regalia α := ⟨p.fee.choose⟩

def curb (x : α → A) (d : A) : A := p.remainder.normal x d

lemma map_curb (x : α → A) (f : A →+* B) (d : A) :
    f (p.curb x d) = p.curb (f ∘ x) (f d) := p.remainder.map_normal ..

lemma curb_eq (x : α → A) (d : A) :
    p.normal x 0 - p.normal x d = d * p.curb x d := by
  let f : U α →+* A := (aeval (fun | some i => x i | none => d)).toRingHom
  have hx : f ∘ xs = x := funext fun i => by simp [f,xs]
  have hd : f (X none) = d := by simp [f]
  have e := congrArg f p.fee.choose_spec
  rw [map_mul,map_sub,p.map_normal,p.map_normal,hx,hd,map_zero] at e
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Regalia
