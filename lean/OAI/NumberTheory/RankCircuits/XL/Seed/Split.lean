module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Cover
public import OAI.NumberTheory.RankCircuits.XL.Seed.Density

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Filter
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {p : Nat.Primes}

lemma Glassy.sum_fixed (g : Glassy K p) {A : Type*} [AddCommMonoid A] (f : V K → A) :
    (∑ a : Emb K, if fr p • a = a then f (post p a) else 0) =
      ∑ v ∈ rows K p, f v := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ post p a) (fun _ m ↦ mem_rows.mpr
    ⟨post_p .., (g.fixed _).mp (Finset.mem_filter.mp m).2⟩) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha b _ e
    obtain ⟨z,rfl⟩ := (g.fiber ..).mp e
    symm
    rw [g.zperiod,(g.fixed _).mp (Finset.mem_filter.mp ha).2]
    simp
  · intro v hv
    obtain ⟨hp,hf⟩ := mem_rows.mp hv
    obtain ⟨a,rfl⟩ := send hp
    exact ⟨a,by simpa [g.fixed],rfl⟩

omit [NumberField K] [NumberField L] in
lemma night [IsTotallyComplex K] (i : K →+* L) : IsTotallyComplex L :=
  letI := i.toAlgebra
  isTotallyComplex_of_algebra K L

namespace Cover
variable {i : K →+* L} {Q : Subgroup (Deck L)} (h : Cover i Q)
include h

lemma fold {A : Type*} [AddCommMonoid A] (f : Emb K → A) :
    (∑ b : Emb L, f (b.comp i)) = Nat.card Q • ∑ a, f a := by
  rw [← Finset.sum_fiberwise _ (fun b : Emb L ↦ b.comp i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f a) (fun _ m ↦ congrArg f
    (Finset.mem_filter.mp m).2),Finset.sum_const,← Set.ncard_coe_finset,← h.fiber_card a]
  congr 2
  ext; simp

lemma active (g : Glassy L p) (b : Emb L) :
    fr p • b = b ↔ fr p • b.comp i = b.comp i ∧ Split i (post p (b.comp i)) := by
  rw [g.fixed,(g.below i).fixed,← below_post,h.above_split]
  have d := g.f_dvd i _ (post_p p b)
  constructor
  · intro e
    rw [e,Nat.dvd_one] at d
    exact ⟨d,e.trans d.symm⟩
  · rintro ⟨d,e⟩; exact e.trans d

lemma density_split [IsTotallyComplex L] :
    Density (Split i) (Nat.card Q : ℝ)⁻¹ := by
  unfold Density
  have src := Score.mul (density_all (K := L)) (Nat.card Q : ℂ)⁻¹
  simp only [Complex.ofReal_one,mul_one,↓reduceIte] at src
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  refine src.congr ((glassy L).mono fun p g ↦ ?_)
  beta_reduce
  rw [← g.sum_fixed (fun _ ↦ (1:ℂ)), ← (g.below i).sum_fixed (fun v ↦ if Split i v then (1:ℂ) else 0),
    inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← nsmul_eq_mul,← h.fold]
  exact Finset.sum_congr rfl fun b _ ↦ by by_cases e : fr p • b.comp i = b.comp i <;> simp [h.active g,e]

lemma upper [IsTotallyComplex K] {A : Type*} [AddCommGroup A]
    {t : Finset (V K)} {q : D K →+ A}
    (hq : IsSmoothQuot t q) (e : ∀ᶠ v in cofinite, Split i v → q v.atom = 0) :
    Nat.card A ≤ Nat.card Q := by
  have := hq.finite
  have := night i
  have d := h.density_split.le (hq.density 0) (e.mono fun _ f _ ↦ f)
  exact_mod_cast (inv_le_inv₀ (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr Nat.card_pos)).mp d

omit [NumberField K] in
lemma rims_free [IsTotallyComplex K] (w : Rim L) : rims.Free Q w := by
  rw [← w.mk_embedding]
  generalize w.embedding = a
  intro g hg e
  change g • _ = _ at e
  rw [InfinitePlace.smul_mk] at e
  rcases InfinitePlace.mk_eq_iff.mp e.symm with e|e
  · ext x; apply a.injective; simpa using (DFunLike.congr_fun e (g x))
  · exact False.elim (IsTotallyComplex.complexEmbedding_not_isReal (a.comp i)
      (RingHom.ext fun x ↦ (DFunLike.congr_fun e (i x)).trans
        (congrArg a (h.fix _ (Q.inv_mem hg) x))))

end Cover

end OAI.NumberTheory.RankCircuits.XL.Seed
