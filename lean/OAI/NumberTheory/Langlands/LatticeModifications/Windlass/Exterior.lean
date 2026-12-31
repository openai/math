module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Fringe
public import OAI.NumberTheory.Langlands.CompoundMatrices
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Metal

/-!
# Exterior reels; the Lie example
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Langlands

open Set.powersetCard _root_.Matrix Langlands.Matrix

variable {n : ℕ} {E I : Type} [DecidableEq E] [Fintype I]
  {w : Weights n E I} {O : Type} [CommRing O]

section Ordered

variable [LinearOrder I]

lemma compound_diagonal (a : I → O) (k : ℕ) :
    (diagonal a).compound k = diagonal (fun b => ∏ i ∈ b.val, a i) := by
  ext s t
  let u := ofFinEmbEquiv.symm s
  let v := ofFinEmbEquiv.symm t
  let e : Matrix I I O := 1
  have h : (diagonal a).submatrix u v =
      diagonal (a ∘ u) * e.submatrix u v := by
    ext
    simp [diagonal_mul, diagonal_apply, e, one_apply]
  have hu : s.val = Finset.univ.map u.toEmbedding :=
    congrArg Subtype.val (ofFinEmbEquiv.apply_symm_apply s).symm
  rw [compound_apply, h, det_mul, det_diagonal]
  change _ * (e.compound k) s t = _
  rw [show e.compound k = 1 from compound_one _, one_apply, diagonal_apply]
  split
  · rw [mul_one, hu, Finset.prod_map]; rfl
  · exact mul_zero _

def Reel.exteriorOrdered (L : Reel w O) (k : ℕ) : Reel (teeth w k) O where
  rep f := {
    toFun x := (L.rep f x).compound k
    map_mul' _ _ := by rw [map_mul, compound_mul]
    map_one' := by rw [map_one, compound_one] }
  natural f g x := by
    dsimp
    rw [L.natural, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, compound_map]
  peg_law f e j u := by
    dsimp
    rw [L.peg_law, compound_diagonal]
    congr 1; funext b
    rw [teeth, pow_zsum, Units.coe_prod]

end Ordered

variable [d : DecidableEq I]

/-- Once and for all choose a basis order compatible with the
equality decider on the axis set. -/
@[implicit_reducible] def axisOrder (I : Type) [Fintype I] [d : DecidableEq I] : LinearOrder I :=
  let p := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  { p with
    toDecidableEq := d
    compare_eq_compareOfLessAndEq := by
      rw [Subsingleton.elim d p.toDecidableEq]
      exact p.compare_eq_compareOfLessAndEq }

def Reel.wedge (L : Reel w O) (k : ℕ) : Reel (teeth w k) O :=
  letI := axisOrder I
  L.exteriorOrdered k

section Model

variable (n E) [Fintype E]

def LieAxes :=
  (Unit ⊕ Natural n E) ⊕ ((k : Teeth (Metal n E)) × Blade (Metal n E) k)

instance : Fintype (LieAxes n E) := by unfold LieAxes; infer_instance

instance : DecidableEq (LieAxes n E) :=
  instDecidableEqSum

def lieWeights : Weights n E (LieAxes n E) :=
  join (join 0 (naturalWeight n E)) (paste (fun _ => teeth (metalWeight n E) _))

lemma balanced_lie : Balanced (lieWeights n E) :=
  ((balanced_idle _).join balanced_natural).join
    (balanced_paste (fun _ => balanced_metal.teeth _))

variable (O)

/-- Trivial, natural, and all exterior powers of Lie,
in the split model. -/
def lie : Reel (lieWeights n E) O :=
  ((idle O _).plus (standardAll n E O)).plus
    (stack (fun _ => (ad n E O).wedge _))

variable {n E}

def lieRead (s : Stroke n E) : LieAxes n E :=
  .inr ⟨_, s.crest (metalWeight n E)⟩

lemma lieLive (s : Stroke n E) :
    (lie n E O).Live s (lieRead s) :=
  Reel.plus_live _ _ (stack_live _ (s.crest_live _ _ balanced_metal s.metal_cross))

end Model

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
