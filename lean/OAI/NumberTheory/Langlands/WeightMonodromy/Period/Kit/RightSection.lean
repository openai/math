module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Postal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest.Collision
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Split.Splitting

/-!
# A right section under non-collision

The instance of lem:splitletters needed in P7 Period: use the simpler
finite lemma Splitting. In the collision contradiction the forward map
is exactly injective, not just asymptotically full rank.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Kit

open ArithmeticGeometry.Langlands SetTheory.Langlands

open NumberField

variable {E : Type} [Field E] [NumberField E]

private theorem sep (x : 𝓞 E) (hx : x ≠ 0) : ∃ g : 𝓞 E →+ ℤ, g x ≠ 0 := by
  let b := Module.Free.chooseBasis ℤ (𝓞 E)
  by_contra! h
  refine hx (b.repr.injective ?_)
  rw [map_zero]
  exact Finsupp.ext fun i => h (b.coord i).toAddMonoidHom

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] [IsUltrametricDist F]

private theorem split_finite (c : Codec E F) (d : ℕ)
    (hτ : ∀ n, FewAdd d (c.τ : Word F n → _)) :
    ∃ k, ∀ n l u z, (hl : l ≤ n) → ¬CodecTest.Collision c l u n z →
      ∃ g : Word F n → Word F n, FewAdd k g ∧
        (∀ x, c.low hl (g x) = g x) ∧
        ∃ hu : u ≤ n, ∀ x,
          g (c.high hu (Word.mk n z * c.low hl x)) = c.low hl x := by
  refine ⟨Split.bound (d * (1*d) * (1*d)) d * d * d, ?_⟩
  intro n l u z hl h
  unfold CodecTest.Collision at h
  push Not at h
  obtain ⟨hu,hi⟩ := h
  have h_shift j : FewAdd d (c.shift n : Word F j → _) := (hτ j).postcomp (c.red n)
  have h_high : FewAdd (1*d) (c.high hu) :=
    (FewAdd.one (f := id) fun _ _ => rfl).sub ((h_shift u).precomp (Word.reduce hu))
  have hf := h_high.comp ((h_shift l).postcomp (AddMonoidHom.mulLeft (Word.mk n z)))
  have hei : Function.Injective (c.τ : Word F n → _) :=
    (show Function.LeftInverse (c.red n) c.τ from c.red_τ).injective
  obtain ⟨g,hg,hg'⟩ := Split.inverse hf hi (hτ n) hei sep
  refine ⟨_, (h_shift l).comp hg', fun x => ?_, hu, fun x => ?_⟩
  · rw [Codec.low, c.reduce_shift hl]
  · exact congrArg _ (hg _)

variable {I : Type} {P : Spread} {U : UFrame I} (K : Kit P U)

private theorem low_apply {A : I → Type} {b} {l : I → ℕ} {i} (h : l i ≤ K.n b i)
    (a : A i) (x) :
    (1 - K.high b l) i a x = (P.sheet b).codec.low h x := by
  rw [Post.sub_apply, Post.one_apply, K.high_apply h, Codec.high, sub_sub_cancel]

/-- One stamp is a right section on the prefix in every evaluation. -/
public theorem exists_section (A : I → Type) (b : Bool) (l u : I → ℕ) (z : I → (P.sheet b).O)
    (h : ∀ᶠ i in U.f, l i ≤ K.n b i ∧
      ¬CodecTest.Collision (P.sheet b).codec (l i) (u i) (K.n b i) (z i)) :
    ∃ g : K.Stamp A b b, g.Static ∧ ∀ (R : Type) [Ring R] (p : Postal K A R),
      (1 - p.hi b l) * p.coeff b (fun i _ => z i) * p.hi b u * p.ev g = 1 - p.hi b l ∧
      p.ev g * (1 - p.hi b l) = p.ev g := by
  let c := (P.sheet b).codec
  obtain ⟨d,hd⟩ := K.few b
  obtain ⟨k,hk⟩ := split_finite c d hd
  have hh : ∀ᶠ i in U.f, ∃ g : K.Cell b i → K.Cell b i, FewAdd k g ∧
      ∃ (hl : l i ≤ K.n b i) (hu : u i ≤ K.n b i),
      (∀ x, c.low hl (g x) = g x) ∧
      (∀ x, g (c.high hu (Word.mk _ (z i) * c.low hl x)) = c.low hl x) := by
    refine h.mono fun i hi => ?_
    obtain ⟨g,hg,hg',hu,hg''⟩ := hk _ _ _ _ hi.1 hi.2
    exact ⟨g,hg,hi.1,hu,hg',hg''⟩
  obtain ⟨g,hg⟩ := U.eventually_exists.mp hh
  refine ⟨⟨fun i _ => g i, k, hg.mono fun _ hi _ => hi.1⟩,
    fun _ _ _ _ => rfl, fun R _ p => ?_⟩
  unfold Postal.hi
  rw [Postal.coeff_apply, ← p.ev_one b, ← map_sub]
  constructor
  · rw [← p.ev_mul, ← p.ev_mul, ← p.ev_mul]
    refine p.ev_congr (hg.mono fun i hi a x => ?_)
    obtain ⟨-,hl,hu,-,hsec⟩ := hi
    rw [Post.mul_apply, Post.mul_apply, Post.mul_apply, K.coef_apply,
      K.low_apply hl, K.high_apply hu]
    exact hsec x
  · rw [← p.ev_mul]
    refine p.ev_congr (hg.mono fun i hi a x => ?_)
    obtain ⟨-,hl,-,him,-⟩ := hi
    rw [Post.mul_apply, K.low_apply hl]
    exact him x

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Kit
