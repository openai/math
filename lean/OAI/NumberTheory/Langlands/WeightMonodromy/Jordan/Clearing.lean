module

import OAI.ArithmeticGeometry.Langlands.Packing

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voice.Bounce

/-!
# Clearing propagation equations

If songs move by a Jordan matrix from the number field, the lifted
equations are exact. Clear denominator, then use a spacing estimate.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField Filter Polynomial ArithmeticGeometry.Langlands.Word

variable {G E K ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Fintype ι]
  {S : Script G E} {V : Voice S K ι}

namespace Clearing

open ArithmeticGeometry.Langlands

variable {N : ℕ} {A B : ℝ} {x y : 𝓞 E}

theorem product (hx : ShortOf (A^N) x) (hy : ShortOf (B^N) y) :
    ShortOf ((A*B)^N) (x*y) := by
  rw [ShortOf, mul_pow]
  push_cast
  exact (house_mul_le ..).trans (mul_le_mul hx hy (house_nonneg _) ((house_nonneg _).trans hx))

theorem sum (hy : ShortOf (A^N) y) (hx : ShortOf (B^N) x) (pos : 0 < N)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : ShortOf ((A+B)^N) (y+x) := by
  rw [ShortOf]
  push_cast
  exact (house_add_le ..).trans ((add_le_add hy hx).trans (pow_add_pow_le ha hb pos.ne'))

theorem neg (hx : ShortOf A x) : ShortOf A (-x) := by simpa [ShortOf,house] using hx

variable {k D : ℕ}

theorem power (x : 𝓞 E) (le : k ≤ D*N) :
    ShortOf (((house (x:E) + 1)^D)^N) (x^k) := by
  rw [ShortOf, ← pow_mul]
  push_cast
  rw [house_pow]
  have := house_nonneg (x:E)
  exact (pow_le_pow_left₀ this (le_add_of_nonneg_right zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_left this) le)

theorem index (c : ℕ) (le : k ≤ D*N) :
    ShortOf (((2:ℝ)^ (D*c))^N) ((k*c : ℕ) : 𝓞 E) := by
  rw [ShortOf, ← pow_mul, mul_right_comm D c]
  exact le_trans (by rw [← Int.cast_natCast, show ∀ i : ℤ, ((i : 𝓞 E):E) = i by simp, house_intCast]; simp)
    (show ((k*c:ℕ):ℝ) ≤ _ by exact_mod_cast
      (le_trans (Nat.mul_le_mul_right c le) (D*N*c).lt_two_pow_self.le))

theorem space (f : Codec E K) (h : 0 < A) :
    ∃ C : ℕ, ∀ {N t : ℕ}, 0 < N → C*N ≤ t →
      ∀ {z}, ShortOf (A^N) z → f.red t z = 0 → z = 0 := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt A f.one_lt_base
  refine ⟨C,fun {N t} pos le {z} bd eq ↦ ?_⟩
  by_contra nz
  apply (pow_lt_pow_left₀ hC h.le pos.ne').not_ge
  rw [← pow_mul]
  exact (pow_le_pow_right₀ f.one_lt_base.le le).trans ((f.spacing eq nz).trans bd)

theorem lift (f : Codec E K) (a b : 𝓞 E) (c D : ℕ) (h : 0 < B) :
    ∃ C : ℕ, ∀ {N k t : ℕ}, 0 < N → k ≤ D*N → C*N ≤ t →
      ∀ {x y z : 𝓞 E}, ShortOf (B^N) x → ShortOf (B^N) y → ShortOf (B^N) z →
        f.red t (b^k * z) = f.red t (a^k * (y + (k*c : ℕ)*x)) →
        b^k * z = a^k * (y + (k*c : ℕ)*x) := by
  have := house_nonneg (a:E)
  have := house_nonneg (b:E)
  obtain ⟨C,hC⟩ := space f
    (show 0 < (house (b:E) + 1)^D * B +
      (house (a:E) + 1)^D * (B + 2^(D*c)*B) by positivity)
  refine ⟨C,fun {N k t} pos le depth {x y z} hx hy hz eq ↦ ?_⟩
  apply sub_eq_zero.mp
  refine hC pos depth ?_ (by rw [map_sub,eq,sub_self])
  rw [sub_eq_add_neg]
  exact sum (product (power b le) hz)
    (neg (product (power a le) (sum hy (product (index c le) hx) pos h.le (by positivity))))
    pos (by positivity) (by positivity)

end Clearing

namespace Voice

/-- One coordinate of Jordan movement. Ordinary eigenvector case: set c=0. -/
def Moves (V : Voice S K ι) (p q : E[X]) (a : E) (c : ℕ) : Prop :=
  ∀ (k : ℕ) (g : G), V.song q (S.w ^ k * g) = V.c.emb a ^ k •
    (V.song q g + ((k*c : ℕ) : K) • V.song p g)

variable (hv : V.Good) {p q : E[X]} (hp : Whole p) (hq : Whole q)
  {c : ℕ} {a : E}

include hv hp hq

private theorem Moves.words (m : V.Moves p q a c)
    (b d : 𝓞 E) (eq : (d:E) * a = b) (k : ℕ) (g : G) (t : ℕ) :
    V.c.red t (d^k) • V.note q t (S.w^k*g) = V.c.red t (b^k) •
      (V.note q t g + V.c.red t (k*c:ℕ) • V.note p t g) := by
  unfold note
  rw [← map_smul, ← map_smul, ← map_add, ← map_smul]
  apply congrArg
  have rd (x : 𝓞 E) : Red (V.c.emb x ^ k) (V.c.red t (x^k)) := by
    simpa using codec_red (t := t) V.c (x^k)
  have ri : Red ((k*c : ℕ) : K) (V.c.red t (k*c:ℕ)) := by
    simpa using codec_red (t := t) V.c (k*c:ℕ)
  rw [← ((redVec_self (hv.song_bd hq _)).smul (rd d)).eq,
    ← (((redVec_self (hv.song_bd hq g)).add
      ((redVec_self (hv.song_bd hp g)).smul ri)).smul (rd b)).eq]
  rw [m, smul_smul, ← mul_pow, ← map_mul, eq]

theorem Moves.clears (m : V.Moves p q a c) : V.Clears p q a c := by
  obtain ⟨b,d,nd,e⟩ := IsFractionRing.div_surjective (𝓞 E) a
  have nz : (d:E) ≠ 0 := by simpa using nonZeroDivisors.ne_zero nd
  have eq : (d:E) * a = b := by rw [mul_comm]; exact (eq_div_iff nz).mp e.symm
  intro D B h
  obtain ⟨C,lift⟩ := Clearing.lift V.c b d c D h
  refine ⟨C,?_⟩
  intro N k t pos le depth g u x y z hx hy hz
  have f := lift pos le depth hx.short hy.short hz.short (by
    rw [map_mul,map_mul,map_add,map_mul,hz.eq,hy.eq,hx.eq]
    simpa only [smul_dotProduct,add_dotProduct,smul_eq_mul] using
      congrArg (· ⬝ᵥ u) (m.words hv hp hq b d eq k g t))
  apply mul_left_cancel₀ (pow_ne_zero k nz)
  rw [← mul_assoc, ← mul_pow, eq]
  exact_mod_cast f

end Voice
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
