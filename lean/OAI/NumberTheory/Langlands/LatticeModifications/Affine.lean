module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.JetSpace
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.Invert
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Affineness and coordinates on the jet group -/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.jet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] {n : ℕ} {E : Type}
    {l m : ℕ∞} {A B : CommAlgCat.{0} k}

variable (n E) in
/-- Coordinates indexed by entries and digits in interval. -/
abbrev Digits (l m : ℕ∞) : Type :=
  E × Fin n × Fin n × {i : ℕ // l ≤ i ∧ i < m}

@[expose] def digits (l : ℕ∞) (x : jet p k n E m A) (t : Digits n E l m) : A :=
  ((x t.1).val t.2.1 t.2.2.1).coeff _ t.2.2.2.property.2

lemma digits_map (φ : A ⟶ B) (x : jet p k n E m A) (t : Digits n E l m) :
    digits l ((jet ..).map φ x) t = φ (digits l x t) :=
  JetRing.coeff_map ..


variable (p k n E m) in
/-- Absolute digit coordinate map. -/
@[expose] def coord : jet p k n E m ⟶ AffSpace (pt k) (Digits n E 0 m) where
  app x := ((), digits 0 x)
  naturality _ _ := Prod.ext rfl (funext fun _ => digits_map ..)

instance : Mono (coord p k n E m) := by
  rw [Space.mono_iff_injective]
  intro A x y h
  funext e; apply Units.ext
  ext i j d hd
  exact congrArg (fun z => z.2 (e, i, j, ⟨d, zero_le, hd⟩)) h

private abbrev AbsPt (A : CommAlgCat.{0} k) := AffSpace (pt k) (Digits n E 0 m) A

private def mat (y : AbsPt (n := n) (E := E) (m := m) A) (h : 0 < m) (e : E) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => y.2 (e, i, j, ⟨0, by simp, by simpa using h⟩)

private def test (y : AbsPt (n := n) (E := E) (m := m) A) (e : E) : A :=
  if h : 0 < m then (mat y h e).det else 1

private lemma test_map (φ : A ⟶ B) (y : AbsPt (n := n) (E := E) (m := m) A) (e : E) :
    test ((AffSpace ..).map φ y) e = φ (test y e) := by
  unfold test; split
  · exact (φ.hom.toRingHom.map_det _).symm
  · exact (map_one φ.hom).symm

variable [ZeroCast k p]

private lemma range_coord (y : AbsPt (n := n) (E := E) (m := m) A) :
    y ∈ Set.range (coord p k n E m).app ↔ ∀ e, IsUnit (test y e) := by
  by_cases h : 0 < m
  · simp only [test, dite_eq_left h, ← Matrix.isUnit_iff_isUnit_det]
    constructor
    · rintro ⟨x,rfl⟩ e
      convert (JetRing.matrix_isUnit_iff h _).mp (x e).isUnit using 1
      ext; exact (JetRing.residue_eq h _).symm
    · intro hy
      let M (e : E) : Matrix (Fin n) (Fin n) (JetRing p m A) :=
        Matrix.of fun i j => .mk p fun d hd => y.2 (e, i, j, ⟨d, zero_le, hd⟩)
      have hu e : IsUnit (M e) := by
        rw [JetRing.matrix_isUnit_iff h]
        convert hy e using 1
        ext i j
        change JetRing.residue h (.mk p _) = _
        rw [JetRing.residue_eq, JetRing.coeff_mk]; rfl
      exact ⟨fun e => (hu e).unit, Prod.ext rfl (funext fun t => JetRing.coeff_mk _ _ t.2.2.2.property.2)⟩
  · refine ⟨fun _ e => by simp [test, h], fun _ => ⟨1, Prod.ext rfl (funext fun t => ?_)⟩⟩
    exact False.elim (h ((zero_le).trans_lt t.2.2.2.property.2))

private lemma affine_pt (ι : Type) : IsAffine (AffSpace (pt k) ι) := by
  let i := ptIso k
  let j : AffSpace (Spec (baseAlg k)) ι ≅ AffSpace (pt k) ι :=
    ⟨AffSpace.map i.inv _, AffSpace.map i.hom _, by
      rw [← AffSpace.map_comp, Iso.inv_hom_id, AffSpace.map_id], by
      rw [← AffSpace.map_comp, Iso.hom_inv_id, AffSpace.map_id]⟩
  exact ⟨_, ⟨asIso (AffSpace.ofSpec _ _) ≪≫ j⟩⟩

variable (p k n E m) in
lemma isAffine : IsAffine (jet p k n E m) :=
  .of_range_units (coord ..) test test_map range_coord (affine_pt _)

variable (p k n E m) in
lemma coord_openImm [Finite E] : OpenImm (coord p k n E m) :=
  .of_range_units_affine (coord ..) test test_map range_coord (affine_pt _)

instance : IsScheme (jet p k n E m) := (isAffine ..).scheme

end OAI.NumberTheory.Langlands.LatticeModifications.jet
