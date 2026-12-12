module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCriterion

/-! Spreading Gaussian elimination, for implicit-lemma applications. -/

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]

private lemma map_transvection (φ : T →+* R) (i j : I) (a : T) :
    φ.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (φ a) := by
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_single]

public lemma Elementary.map (φ : T →+* R) {s : Set T} (s' : Set R)
    (h : ∀ x ∈ s, φ x ∈ s') {G : Matrix I I T} (hG : Elementary s G) :
    Elementary s' (φ.mapMatrix G) := by
  rcases hG with ⟨d, rfl, hd⟩ | ⟨i, j, x, hne, rfl, hx⟩
  · exact Or.inl ⟨fun i => Units.map φ.toMonoidHom (d i), Matrix.diagonal_map (map_zero φ),
      fun i => ⟨h _ (hd i).1, h _ (hd i).2⟩⟩
  · exact Or.inr ⟨i, j, φ x, hne, map_transvection .., h _ hx⟩

/-- Any model in which we have a certain finite set of coefficients supports
a decomposition into elementary factors. -/
public theorem factor_spread (M : Matrix I I K) (h : M.det ≠ 0) :
    ∃ (S : Finset K) (l : ℕ), ∀ {T : Type} [CommRing T]
      (ι : T →+* K) (_ : Function.Injective ι) (s : Set T) (_ : ↑S ⊆ ι '' s),
      ∃ ls : List (Matrix I I T), ls.length = l ∧ ι.mapMatrix ls.prod = M ∧
        ∀ G ∈ ls, Elementary s G := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨Finset.univ.image d ∪ Finset.univ.image (fun i => (d i)⁻¹), 1, ?_⟩
    intro T _ ι hι s hs
    choose x hx ex using fun i => show d i ∈ ι '' s from hs (by simp)
    choose y hy ey using fun i => show (d i)⁻¹ ∈ ι '' s from hs (by simp)
    have eq i : x i * y i = 1 := hι (by
      rw [map_mul, ex, ey, map_one, mul_inv_cancel₀ (hd i (Finset.mem_univ _))])
    refine ⟨[Matrix.diagonal x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ι)]
      simp only [ex]
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inl ⟨fun i => Units.mkOfMulEqOne _ _ (eq i), rfl, fun i => ⟨hx i, hy i⟩⟩
  · intro t
    refine ⟨{t.c}, 1, ?_⟩
    intro T _ ι _ s hs
    obtain ⟨x, hx, e⟩ := hs (Finset.mem_singleton_self _)
    refine ⟨[Matrix.transvection t.i t.j x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, map_transvection, e]; rfl
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inr ⟨_, _, _, t.hij, rfl, hx⟩
  · intro A B _ _ ihA ihB
    obtain ⟨SA, lA, ha⟩ := ihA
    obtain ⟨SB, lB, hb⟩ := ihB
    refine ⟨SA ∪ SB, lA + lB, ?_⟩
    intro T _ ι hι s hs
    rw [Finset.coe_union, Set.union_subset_iff] at hs
    obtain ⟨as, la, ea, ha⟩ := ha ι hι s hs.1
    obtain ⟨bs, lb, eb, hb⟩ := hb ι hι s hs.2
    exact ⟨as ++ bs, by rw [List.length_append, la, lb],
      by rw [List.prod_append, map_mul, ea, eb],
      fun _ h' => (List.mem_append.mp h').elim (ha _) (hb _)⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian
