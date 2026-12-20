module

public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import OAI.NumberTheory.ShaAV.NN.Space

/-!
# Noether normalization for an abelian variety

Input for the packet construction.
-/

public section
set_option autoImplicit false

namespace SAV.NN

/-- Normalization and detection lemmas for parameter charts. -/
class Normalization : Prop where
  /-- Some chart has a recursion relative to the variables. -/
  exists_rec (X : AV) :
    ∃ (p : X.Params) (c : ℕ), (∀ F : OAI.NumberTheory.ShaFiniteness.Amb, X.Defined F → p.Defined F) ∧
      Rec (axes _ ℂ) (space (p.arc 0).coord) c
  /-- Expansion at a regular center detects forms. -/
  detect {X : AV} (p : X.Params) {x : X} (hx : p.Reg x)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d)
    (h : MvPolynomial.aeval (p.arc x).coord f = 0) : X.ev f = 0

end SAV.NN
