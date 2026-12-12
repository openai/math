module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Wedge products and bases -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open GA Module

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable (D : Diff P) {n : ℕ}

@[expose] def wedge (n : ℕ) : D.Omega [⋀^Fin n]→ₗ[A] D.cdga.Piece n :=
  (Exterior.power A _ n).toLinearMap.compAlternatingMap (exteriorPower.ιMulti A n)

lemma coe_wedge (v : Fin n → D.Omega) :
    (D.wedge n v : D.cdga) = (List.ofFn (D.ι ∘ v)).prod := rfl

lemma Allows.pieceMap_wedge {D : Diff P} {E : Diff Q} {f : A →+* B} {φ : P.Hom Q f}
    (h : D.Allows E φ) (v : Fin n → D.Omega) :
    h.pieceMap _ (D.wedge n v) = E.wedge n (h.omegaMap ∘ v) :=
  Piece.ext (Exterior.map_ιMulti h.omegaMap v)


lemma wedge_span {s : Set D.Omega} (hs : Submodule.span A s = ⊤) :
    Submodule.span A (D.wedge n '' {v | Set.range v ⊆ s}) = ⊤ := by
  let e : _ ≃ₗ[A] D.cdga.Piece n := Exterior.power A D.Omega n
  change Submodule.span A ((e.toLinearMap ∘ exteriorPower.ιMulti A n) '' _) = ⊤
  rw [Set.image_comp, ← Submodule.map_span, exteriorPower.ιMulti_span_of_span _ _ _ hs]
  simp

variable {ι : Type*}

section
variable [LinearOrder ι] (b : Basis ι A D.Omega)

/-- Induced basis in degree n. -/
def wedgeBasis (n : ℕ) (b : Basis ι A D.Omega) :
    Basis (Set.powersetCard ι n) A (D.cdga.Piece n) :=
  (b.exteriorPower n).map (Exterior.power A _ n)

lemma wedgeBasis_apply (s) :
    D.wedgeBasis n b s =
      D.wedge n (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [wedgeBasis, Basis.map_apply, exteriorPower.basis_apply]; rfl

end

lemma piece_subsingleton_neg {i : ℤ} (h : i < 0) : Subsingleton (D.cdga.Piece i) := by
  constructor
  intro x y
  apply Piece.ext
  have z (x : D.cdga.Piece i) : x.val = 0 := by
    have hx := x.property
    rwa [D.cdga_nonneg i h] at hx
  rw [z, z]


lemma piece_free (b : Basis ι A D.Omega) (i : ℤ) : Module.Free A (D.cdga.Piece i) := by
  classical
  cases i with
  | ofNat n =>
    let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    exact Free.of_basis (D.wedgeBasis n b)
  | negSucc n =>
    have := D.piece_subsingleton_neg (Int.negSucc_lt_zero n)
    infer_instance

lemma piece_subsingleton [_root_.Finite ι] (b : Basis ι A D.Omega) {i : ℤ}
    (h : Nat.card ι < i) : Subsingleton (D.cdga.Piece i) := by
  classical
  lift i to ℕ using by omega
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  constructor
  intro x y
  apply (D.wedgeBasis i b).repr.injective
  ext s
  have e : i ≤ Nat.card ι :=
    Nat.card_fin i ▸ Nat.card_le_card_of_injective _
      (Set.powersetCard.ofFinEmbEquiv.symm s).injective
  omega

end OAI.NumberTheory.Transcendence.Diff
