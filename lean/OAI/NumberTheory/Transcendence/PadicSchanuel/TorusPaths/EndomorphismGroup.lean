module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.Basic

/-!
# The group of matrix endomorphisms

A presentation isomorphism from a register to itself is a family of
invertible matrices. Composition gives these isomorphisms a group structure,
and evaluation at an index is a homomorphism to the general linear group.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Matrix

variable {ι : Type} {w : ThermalScale ι} {X : ThermalReg w}

scoped instance : Group (X ⇝ X) where
  mul g h := h ⨟ g
  one := idG
  inv := invG
  mul_assoc g h j := (Circuit.seq_assoc j h g).symm
  one_mul := seq_id
  mul_one := id_seq
  inv_mul_cancel := self_seq_inv

lemma one_eq_idG : (1 : X ⇝ X) = idG := rfl
lemma mul_eq_seq (g h : X ⇝ X) : g * h = h ⨟ g := rfl
lemma inv_eq_invG (g : X ⇝ X) : g⁻¹ = invG g := rfl

def evalGL (i : ι) : (X ⇝ X) →* GL (X i) ℂ where
  toFun g := ⟨g.mat i, g.back i, g.forward i, g.backward i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
