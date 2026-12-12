module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Op
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Matrices of operations
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

def SP.av {A : AGp (Sp qbar)} (hA : A.AbVar) : SP where
  alg := A.alg
  smooth := hA.smooth
  projective := hA.projective
  connected := by
    have := hA.geo
    exact GeometricallyConnected.connectedSpace_of_subsingleton A.alg.π

namespace Op

variable (g : Op) (X Y : SP) {i : ℤ}
variable {m n : Type} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

def gl (b : Basis m ℂ (X.H ℂ i)) : GL m ℂ where
  val := LinearMap.toMatrix b b (g.act X i).toLinearMap
  inv := LinearMap.toMatrix b b (g.act X i).symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix_comp]; simp
  inv_val := by rw [← LinearMap.toMatrix_comp]; simp

variable (b : Basis m ℂ (X.H ℂ i))

lemma gl_val :
    (g.gl X b).val = LinearMap.toMatrix b b (g.act X i).toLinearMap := rfl

lemma gl_apply (j k : m) : g.gl X b j k = b.repr (g.act X i (b k)) j := by
  exact LinearMap.toMatrix_apply ..

lemma act_basis (j : m) : g.act X i (b j) = ∑ k, g.gl X b k j • b k := by
  simp only [gl_apply, b.sum_repr]

lemma gl_pull (c : Basis n ℂ (Y.H ℂ i)) (f : X.alg ⟶ Y.alg) :
    let M := LinearMap.toMatrix c b (pullH ℂ (f.an SP.qc) i)
    M * (g.gl Y c).val = (g.gl X b).val * M := by
  dsimp only
  rw [gl_val, gl_val, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  exact congrArg _ (LinearMap.ext fun x => (g.pull X Y f x).symm)

lemma gl_change (c : Basis n ℂ (X.H ℂ i)) :
    b.toMatrix c * (g.gl X c).val = (g.gl X b).val * b.toMatrix c := by
  simpa only [SFT.id_an, pullH_id, LinearMap.toMatrix_id_eq_basis_toMatrix]
    using g.gl_pull X X b c (𝟙 _)

end Op

end OAI.NumberTheory.Transcendence.MixedTate.Andre
