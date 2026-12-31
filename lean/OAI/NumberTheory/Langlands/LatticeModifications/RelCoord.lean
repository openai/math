module

public import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Relative coordinates on jet groups -/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.jet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] {n : ℕ} {E : Type}
    {l m : ℕ∞} {A B : CommAlgCat.{0} k}

variable (p k n E) in
/-- Digits over a shorter jet. -/
@[expose] def relCoord (h : l ≤ m) :
    jet p k n E m ⟶ AffSpace (jet p k n E l) (Digits n E l m) where
  app x := ((lower h).app x, digits l x)
  naturality _ _ := Prod.ext ((lower h).naturality ..) (funext fun _ => digits_map ..)

@[reassoc (attr := simp)]
lemma relCoord_π (h : l ≤ m) :
    relCoord p k n E h ≫ AffSpace.π .. = lower h := rfl

instance (h : l ≤ m) : Mono (relCoord p k n E h) := by
  rw [Space.mono_iff_injective]
  intro A x y hxy
  have he : (lower h).app x = (lower h).app y := congrArg Prod.fst hxy
  funext e; apply Units.ext
  ext i j d hd
  by_cases hdl : d < l
  · rw [← JetRing.coeff_lower h _ d hdl, ← JetRing.coeff_lower h _ d hdl]
    exact congrArg (fun z => ((z e).val i j).coeff _ hdl) he
  · exact congrArg (fun z => z.2 (e, i, j, ⟨d, le_of_not_gt hdl, hd⟩)) hxy

variable [ZeroCast k p] (p k n E) in
lemma relCoord_isIso (hl : 0 < l) (h : l ≤ m) :
    IsIso (relCoord p k n E h) := by
  rw [Space.isIso_iff_bijective]
  intro A
  refine ⟨(Space.mono_iff_injective _).mp inferInstance _, ?_⟩
  rintro ⟨x,y⟩
  let M (e : E) : Matrix (Fin n) (Fin n) (JetRing p m A) :=
    Matrix.of fun i j => .mk p fun d hd =>
      if hdl : d < l then ((x e).val i j).coeff _ hdl
      else y (e, i, j, ⟨d, le_of_not_gt hdl, hd⟩)
  have hM e i j : JetRing.lower h (M e i j) = (x e).val i j := by
    ext d hd
    simp [M, hd]
  have hu e : IsUnit (M e) := by
    rw [JetRing.matrix_isUnit_iff (hl.trans_le h)]
    convert (JetRing.matrix_isUnit_iff hl _).mp (x e).isUnit using 1
    ext i j
    change JetRing.residue (hl.trans_le h) (M e i j) = JetRing.residue hl _
    rw [← hM, JetRing.residue_lower]
  refine ⟨fun e => (hu e).unit, Prod.ext (funext fun e => Units.ext (Matrix.ext (hM e))) ?_⟩
  funext ⟨e,i,j,d,hld,hd⟩
  change (M e i j).coeff d hd = _
  simp [M, not_lt.mpr hld]

instance digitFinite (l : ℕ∞) (m : ℕ) :
    Finite {i : ℕ // l ≤ i ∧ (i : ℕ∞) < m} :=
  Finite.of_injective (fun i => (⟨i, by exact_mod_cast i.property.2⟩ : Fin m))
    fun _ _ h => Subtype.ext (congrArg Fin.val h)

instance [Finite E] (l : ℕ∞) (m : ℕ) : Finite (Digits n E l m) :=
  inferInstanceAs (Finite (_ × _))

variable (n E) in
lemma card_digits (l m : ℕ) :
    Nat.card (Digits n E l m) = (m-l) * (Nat.card E * n^2) := by
  let e : {i : ℕ // (l : ℕ∞) ≤ i ∧ (i : ℕ∞) < m} ≃ Fin (m-l) := {
    toFun i := ⟨i.val - l, by have := i.property; norm_cast at this; omega⟩
    invFun j := ⟨j.val+l, by norm_cast; omega⟩
    left_inv i := Subtype.ext (Nat.sub_add_cancel (by exact_mod_cast i.property.1))
    right_inv j := Fin.ext (Nat.add_sub_cancel ..) }
  simp only [Digits, Nat.card_prod, Nat.card_congr e, Nat.card_fin, sq]
  ac_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.jet
