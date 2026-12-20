module

public import OAI.NumberTheory.ShaAV.Twist.Ram
public import OAI.NumberTheory.ShaAV.Torus.Division

/-!
# Division and grid fields on an abelian variety

Torus uniformization gives the required facts on divisibility and torsion.
In particular, for the grid field we need only adjoin `2 g` generators,
giving degree polynomial in the grid parameter.
-/

public section
noncomputable section
namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness Module

variable [TorusKit] (X : AV) {F K : Amb} [NumberField F] [NumberField K] {m : ℕ}

lemma torsion_ncard (m : ℕ) (pos : 0 < m) :
    {t : X | m • t = 0}.ncard = m ^ (2 * X.g) := by
  rw [← Nat.card_coe_set_eq]
  exact X.torsion_card m pos

lemma auto_regular (d : X.Defined F) : (X.auto d).Regular where
  modest := X.auto_modest d
  div := X.nsmul_surjective
  finite m pos := by
    have : NeZero m := ⟨pos.ne'⟩
    exact X.torsion_finite m

lemma rat_nsmul_alg_iff [X.Algebraic] (pos : 0 < m) {x : X} :
    X.Rat alg (m • x) ↔ X.Rat alg x := by
  obtain ⟨L, _, d⟩ := Algebraic.exists_defined (X := X)
  rw [← X.auto_smooth_iff d, ← X.auto_smooth_iff d]
  exact (X.auto_regular d).smooth_nsmul_iff pos

lemma rat_alg_torsion [X.Algebraic] (pos : 0 < m) {x : X} (hx : m • x = 0) :
    X.Rat alg x :=
  X.alg_torsion pos hx

theorem exists_division_field (d : X.Defined F) (h : F ≤ K) (pos : 0 < m)
    {x : X} (hx : X.Rat K (m • x)) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ m ^ (2 * X.g) * finrank ℚ K ∧
      X.Rat L x ∧
      ∀ p, (X.auto d).InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  obtain ⟨L, _, hL, hdeg, hd, he⟩ := GAction.exists_division_field (X.auto_regular d)
    h pos ((X.auto_defined_of_le d h).mpr hx)
  rw [X.torsion_ncard m pos] at hdeg
  exact ⟨L, inferInstance, hL, hdeg, (X.auto_defined_of_le d (h.trans hL)).mp hd, he⟩

private lemma torsion_gens (m : ℕ) (pos : 0 < m) :
    ∃ x : Fin (2 * X.g) → X, (∀ i, m • x i = 0) ∧
      ∀ H : AddSubgroup X, (∀ i, x i ∈ H) → X.torsion m ≤ H := by
  have : NeZero m := ⟨pos.ne'⟩
  let e := X.torsionEquiv m pos
  let f := (X.torsion m).subtype.comp e.symm.toAddMonoidHom
  refine ⟨fun i => f (Pi.single i 1), fun i => (e.symm (Pi.single i 1)).property, ?_⟩
  intro H h t ht
  obtain ⟨z, hz⟩ := e.symm.surjective ⟨t, ht⟩
  have hz' : z = ∑ i, (z i).val • Pi.single i 1 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp
  rw [← show f z = t from congrArg Subtype.val hz, hz', map_sum]
  exact H.sum_mem fun i _ => by rw [map_nsmul]; exact H.nsmul_mem (h i) _

theorem exists_grid_field (d : X.Defined F) (h : F ≤ K) (pos : 0 < m) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ m ^ ((2 * X.g)^2) * finrank ℚ K ∧
      (∀ t : X, m • t = 0 → X.Rat L t) ∧
      ∀ p, (X.auto d).InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  obtain ⟨x, hx, hgen⟩ := X.torsion_gens m pos
  obtain ⟨L, _, hL, hdeg, hd, he⟩ := GAction.exists_division_field_many (X.auto_regular d)
    h pos x (fun i => by rw [hx]; exact (X.auto d).defined_zero K) Finset.univ
  rw [X.torsion_ncard m pos, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← sq] at hdeg
  exact ⟨L, inferInstance, hL, hdeg, fun t ht =>
    (X.auto_defined_of_le d (h.trans hL)).mp
      (hgen ((X.auto d).fixed L) (fun i => hd i (Finset.mem_univ _)) ht), he⟩

end SAV.AV
