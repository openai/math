module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small

/-!
# LCQ on symbols and on Omega
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace LCQ

open PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]

lemma partition (c : LCQ R) :
    ∃ e : Set.range c → R, (∀ i, IsIdempotentElem (e i)) ∧
      ∀ i x, x ∈ basicOpen (e i) ↔ c x = i := by
  choose e he h using fun i : Set.range c =>
    exists_idempotent_basicOpen_eq_of_isClopen
      (c.isLocallyConstant.isClopen_fiber i.val)
  exact ⟨e,he,fun i => Set.ext_iff.mp (h i).symm⟩

lemma lift_finite (c : LCQ R) :
    ∃ s : Set R, s.Finite ∧ (∀ x ∈ s, IsIdempotentElem x) ∧
      ∀ {S : Type} [CommRing S] (f : S →+* R), Function.Injective f → s ⊆ Set.range f →
        ∃ b, LCQ.map f b = c := by
  classical
  obtain ⟨e,he,h⟩ := c.partition
  let := c.range_finite.fintype
  refine ⟨_,Set.finite_range e,Set.forall_mem_range.mpr he,fun {S} _ f hf hi => ?_⟩
  choose u hu using fun i => hi (Set.mem_range_self i)
  have cl i : IsClopen (basicOpen (u i) : Set _) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨_, hf (by rw [map_mul, hu]; exact he i),rfl⟩
  let b (i : Set.range c) : LCQ S := (LocallyConstant.const _ i.val).indicator (cl i)
  refine ⟨∑ i, b i, LCQ.ext fun x => ?_⟩
  let j : Set.range c := ⟨c x, Set.mem_range_self x⟩
  have hx i : PrimeSpectrum.comap f x ∈ (basicOpen (u i) : Set _) ↔ j = i := by
    change x ∈ basicOpen (f (u i)) ↔ _
    rw [hu, h, Subtype.ext_iff]
  rw [map_apply, sum_apply, Finset.sum_eq_single j]
  · exact (Set.indicator_of_mem ((hx _).mpr rfl) (fun _ => j.val))
  · intro i _ h
    exact Set.indicator_of_notMem ((hx _).not.mpr (Ne.symm h)) (fun _ => i.val)
  · simp

end LCQ

namespace Forms

open Filter CategoryTheory Sites TensorProduct

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R} [Points k]

lemma Deco.pb_lcq (d : Deco R) {p} (hp : p ∈ LinearMap.range (Phi.map d.inc))
    (c : LCQ R) : c • p ∈ LinearMap.range (Phi.map d.inc) := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨_,_,hs,h⟩ := c.lift_finite
  obtain ⟨b,hb⟩ := h d.inc.hom.toRingHom Subtype.val_injective
    (fun _ hx => ⟨⟨_,d.pb_idem (hs _ hx)⟩,rfl⟩)
  exact ⟨b • p, by rw [Phi.map_lcq_smul,hb]⟩

variable [HaveOmega k]

lemma Deco.ores_ext {ι : Type} [Finite ι] (u : ι → R)
    (hu : Ideal.span (Set.range u) = ⊤) {x y : d.O}
    (h : ∀ i, d.ores (u i) x = d.ores (u i) y) : x = y := by
  rw [← sub_eq_zero, ← Deco.small_const]
  apply Deco.Tiny.toSmall
  rw [Deco.tiny_iff]
  refine ⟨_, Budget.valid_bot _, Nat.card ι, _, tendsto_tol, fun _ => ?_⟩
  exact Budget.affords_of_on hu le_rfl (fun i =>
    ⟨0, by rw [map_sub,h,map_zero,sub_self],Budget.Tiny.zero⟩)

lemma realize_lcq (c : LCQ R) (a b : Symbol d) (h : ∀ n, b n = c • a n) :
    Expr.realize (1 ⊗ₜ[ℚ] b) =
      d.act (toComplex c.toReal) (Expr.realize (1 ⊗ₜ[ℚ] a)) := by
  rw [← Expr.realize_smul, smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨e,_,he⟩ := c.partition
  have := c.range_finite.fintype
  have hu : Ideal.span (Set.range e) = ⊤ := by
    by_contra hn
    obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hn
    let x : PrimeSpectrum R := ⟨M,hM.isPrime⟩
    exact (he ⟨_,Set.mem_range_self x⟩ x).mpr rfl
      (hle (Ideal.subset_span (Set.mem_range_self _)))
  apply Deco.ores_ext e hu
  intro i
  let f := toAway R (e i)
  have hc : LCQ.map f.hom.toRingHom c = algebraMap ℚ _ i.val := by
    ext x
    rw [LCQ.map_apply, LCQ.algebraMap_apply]
    exact (he i _).mp (fun h => x.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (toAway_unit _ _)))
  have hb : Symbol.map (d.hom_push f) b = i.val • Symbol.map (d.hom_push f) a := by
    ext n
    rw [Symbol.map_apply, Symbol.smul_apply, Symbol.map_apply, h,
      Phi.map_lcq_smul, hc, algebraMap_smul]
  rw [Deco.ores_realize, Deco.ores_realize]
  unfold Expr.restrict
  rw [Expr.map_tmul, Expr.map_tmul, hb, map_one, LCQ.map_toReal, hc]
  rw [tmul_smul, smul_tmul', AlgHom.commutes, Algebra.smul_def, mul_one]
