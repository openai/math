module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Incidence
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Red
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.FiberRank
import OAI.NumberTheory.Langlands.AG.Space.PointValues

/-! # Detecting elementary intervals over perfect fields -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]

variable (p) in
private lemma residue (q : Ideal A) [q.IsPrime] : PerfectRing q.ResidueField p := by
  let K := q.ResidueField
  have := ZeroCast.algebra A K p
  have := ZeroCast.charP K p
  have root := (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective
  refine ⟨frobenius_inj K p, fun x => ?_⟩
  obtain ⟨a, b, nb, h⟩ : ∃ a b, algebraMap A K b ≠ 0 ∧ x * algebraMap A K b = algebraMap A K a := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ q)) x
    have nb := (IsLocalization.map_units K b).ne_zero
    obtain ⟨a', ea⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', eb⟩ := Ideal.Quotient.mk_surjective (b : A ⧸ q)
    refine ⟨a', b', ?_⟩
    rw [IsScalarTower.algebraMap_eq A (A ⧸ q) K]
    rw [RingHom.comp_apply, RingHom.comp_apply,
      show algebraMap A (A ⧸ q) b' = _ from eb,
      show algebraMap A (A ⧸ q) a' = _ from ea]
    exact ⟨nb, hab⟩
  obtain ⟨u, hu⟩ := root a
  obtain ⟨v, hv⟩ := root b
  refine ⟨algebraMap A K u / algebraMap A K v, ?_⟩
  change _ ^ p = _
  dsimp only at hu hv
  rw [div_pow, ← map_pow, ← map_pow, hu, hv, div_eq_iff nb, h]

variable {n r : ℕ}

lemma down_of_field {L M : Lat p n A} (c : Commens L M)
    (h : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      Lat.Down r (L.map φ) (M.map φ)) :
    Lat.Down r L M := by
  have le : M ≤ L := Lat.field_le c.symm fun φ => (h φ).le
  have sh : shrinkBy 1 L ≤ M :=
    Lat.field_le ((Commens.shrink_self 1 L).trans c) fun φ => by
      rw [Lat.map_shrink]
      exact (h φ).shrink_le
  refine ⟨le, fun x hx => Lat.scale_one x ▸ (Lat.shrink_le ..).mp sh x hx, ?_⟩
  have := L.rank_red.finite
  have : IsReduced A := ⟨fun x hx =>
    Space.perfect_zero p x (fun _ _ _ _ φ => (hx.map φ).eq_zero)⟩
  change HasRank A (L.Quot M) r
  refine FiberRank.rank fun q => ?_
  let K := q.asIdeal.ResidueField
  have := ZeroCast.algebra A K p
  have := residue p q.asIdeal
  let φ := algebraMap A K
  have bc := (Lat.Move.base p n φ).isBC_quotMap le rfl rfl
  exact (h φ).hasRank.equiv (bc.compare (isBC_extendSL A K _))

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
