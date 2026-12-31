module

public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Rank in short exact sequences
-/

public section

namespace OAI.NumberTheory.Langlands

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P] {m n p : ℕ}
variable {i : M →ₗ[R] N} {q : N →ₗ[R] P}

lemma FiniteProjective.of_prod_left (h : FiniteProjective R (M × P)) :
    FiniteProjective R M :=
  h.retract (LinearMap.inl ..) (LinearMap.fst ..) rfl

lemma HasRank.of_prod_left (h : HasRank R (M × P) n) (hp : HasRank R P p) :
    HasRank R M (n - p) := by
  have hm := h.toFiniteProjective.of_prod_left
  refine ⟨hm, fun x ↦ ?_⟩
  cases hm
  have := hp.projective
  have := hp.finite
  rw [← h.rank x, Module.rankAtStalk_prod, Pi.add_apply, hp.rank, Nat.add_sub_cancel]

lemma FiniteProjective.equiv_prod (hp : FiniteProjective R P) (he : Function.Exact i q)
    (hi : Function.Injective i) (hq : Function.Surjective q) :
    Nonempty (N ≃ₗ[R] M × P) := by
  have := hp.projective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  exact ⟨(he.splitSurjectiveEquiv hi ⟨s, hs⟩).1⟩

lemma HasRank.of_exact_left (hn : HasRank R N n) (hp : HasRank R P p)
    (he : Function.Exact i q) (hi : Function.Injective i) (hq : Function.Surjective q) :
    HasRank R M (n - p) := by
  obtain ⟨e⟩ := hp.toFiniteProjective.equiv_prod he hi hq
  exact (hn.equiv e).of_prod_left hp

lemma HasRank.of_exact_right (hn : HasRank R N n) (hm : HasRank R M m)
    (hp : FiniteProjective R P) (he : Function.Exact i q)
    (hi : Function.Injective i) (hq : Function.Surjective q) :
    HasRank R P (n - m) := by
  obtain ⟨e⟩ := hp.equiv_prod he hi hq
  exact (hn.equiv (e.trans (.prodComm ..))).of_prod_left hm

lemma HasRank.of_exact (hm : HasRank R M m) (hp : HasRank R P p)
    (he : Function.Exact i q) (hi : Function.Injective i) (hq : Function.Surjective q) :
    HasRank R N (m + p) := by
  obtain ⟨e⟩ := hp.toFiniteProjective.equiv_prod he hi hq
  exact (hm.prod hp).equiv e.symm

variable {K : Submodule R M}

lemma HasRank.of_quotient (hm : HasRank R M m) (hq : HasRank R (M ⧸ K) n) :
    HasRank R K (m - n) :=
  hm.of_exact_left hq (LinearMap.exact_subtype_mkQ K) K.injective_subtype K.mkQ_surjective

/-- Subbundles of rank `n` may be classified instead by the quotient rank. -/
lemma HasRank.subbundle_iff (hm : HasRank R M m) (hn : n ≤ m) :
    HasRank R K n ∧ FiniteProjective R (M ⧸ K) ↔ HasRank R (M ⧸ K) (m - n) := by
  constructor
  · rintro ⟨hk, hq⟩
    exact hm.of_exact_right hk hq (LinearMap.exact_subtype_mkQ K)
      K.injective_subtype K.mkQ_surjective
  · intro h
    exact ⟨by simpa only [Nat.sub_sub_self hn] using hm.of_quotient h, h.toFiniteProjective⟩

lemma HasRank.injective_of_surjective (hm : HasRank R M m) (hn : HasRank R N m)
    {f : M →ₗ[R] N} (hf : Function.Surjective f) : Function.Injective f := by
  have he : Function.Exact f.ker.subtype f := by intro x; simp
  have hk := hm.of_exact_left hn he f.ker.injective_subtype hf
  rw [Nat.sub_self] at hk
  have := hk.subsingleton
  exact LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : f.ker) 0)))

end OAI.NumberTheory.Langlands
