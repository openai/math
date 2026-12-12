module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
import OAI.NumberTheory.Transcendence.Arith.Place.Approx

/-!
# Clipping for an adelic vector space over algebraic numbers

A low-rank correction to a matrix of controlled determinant cost,
resulting in small height. The same argument will be used

* absolutely, i.e. over the algebraic closure of ℚ, and
* over the Gaussian field.

We isolate two conditions: archimedean rounding in the integers of
the field; normalization of a tuple into an integral archimedean box.

### Idea

We are given determinant cost at most nH; fix a scale
T ≍ (H + log(n+1) + 1) / ε. Work on matrices with an identity
row block (this suffices for graph clipping). Whenever the entry
log-height E exceeds T:

* At each place, pivot on a largest entry. The transformation of columns
  costs rank one. Its determinant is the reciprocal pivot. Thus the
  mean local log determinant-cost potential decreases by E.
* Patch the rank-one differences by a single global matrix of rank
  O(E/T), up to integral errors (at infinity, errors of size
  exp(O(T)) times this rank).

Thus the total rank cost for obtaining log-height O(T) is O(εn).

To patch, we have outer products whose first factor is locally bounded;
approximate the other factor by a global vector (by rounding), of
log-height O(E). Normalize it and divide into O(E/T) digits of O(T)
bits each (meaning integral and in an archimedean box with log size O(T),
without making a claim about information content when the field isn't fixed).
For each digit, globalize the coefficient multiplying it by one last appeal to
rounding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

namespace Clipping

/-- The two hypotheses for clipping. -/
class Properties (K : Type) [Field K] [CharZero K] : Prop where
  round (c : K) : ∃ z : K,
    (∀ v : Emb K, v.base ≠ none → v.abv z ≤ 1) ∧
    ∀ v : Emb K, v.base = none → v.abv (c - z) ≤ 4
  box {I : Type} [Finite I] (y : I → K) :
    ∃ a : K, a ≠ 0 ∧ ∀ (v : Emb K) (i : I),
      v.abv (a * y i) ≤ exp (v.arch (affineHeight y + 2))

variable {K : Type} [Field K]

-- Simple data can be evaluated after restriction to a number field.
private structure Simple {A : Type*} (f : Emb K → A) : Prop where
  finite : (Set.range f).Finite
  factors : ∃ s : Set K, s.Finite ∧ ∀ v w : Emb K,
    (∀ x ∈ s, v.abv x = w.abv x) → f v = f w

private theorem Simple.comp {A B : Type*} {f : Emb K → A} (h : Simple f) (g : A → B) :
    Simple (fun v => g (f v)) where
  finite := (h.finite.image g).subset (by rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩)
  factors := by
    obtain ⟨s, hs, hf⟩ := h.factors
    exact ⟨_, hs, fun v w e => congrArg g (hf v w e)⟩

open Filter in
private theorem split_places [NumberField K] (c : Place K → K) (hc : (Set.range c).Finite) :
    ∃ a b : K, (∀ v : Place K, v.base = none → v.abv (c v - a) ≤ 1) ∧
      ∀ v : Place K, v.base ≠ none → v.abv (c v - b) ≤ 1 := by
  let d (v : Place K) := algebraMap K v.Completion (c v)
  obtain ⟨a, ha⟩ := Place.weak_approx Function.injective_id Place.finite_isInf d
    (ε := fun _ => 1) (fun _ _ => zero_lt_one)
  have h : ∀ᶠ v : Place K in cofinite, ‖d v‖ ≤ 1 := by
    have : ∀ᶠ v : Place K in cofinite, ∀ x ∈ Set.range c, v.abv x ≤ 1 :=
      (eventually_all_finite hc).mpr (fun x _ => Place.eventually_le_one x)
    filter_upwards [this] with v hv
    rw [Place.norm_algebraMap]
    exact hv _ ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := FinPlace.strong_approx (fun v => d v.place)
    (Place.eventually_iff_fin.mp h) (R := fun _ => 1) (fun _ => zero_lt_one)
    (.of_forall fun _ => le_rfl)
  refine ⟨a, b, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← Place.norm_algebraMap, map_sub, norm_sub_rev]
    exact (ha v hv).le
  · rw [← Place.norm_algebraMap, map_sub, norm_sub_rev]
    cases v with
    | inf _ => exact (hv rfl).elim
    | fin w => exact hb w

private def Small (v : Emb K) (x : K) (r : ℝ) :=
  v.abv x ≤ if v.base = none then r else 1

private theorem small_exp {v : Emb K} {x : K} {r : ℝ} :
    Small v x (exp r) ↔ v.abv x ≤ exp (v.arch r) := by
  unfold Small Emb.arch
  split <;> simp

private theorem Small.mono {v : Emb K} {x : K} {a b : ℝ}
    (h : Small v x a) (hle : a ≤ b) : Small v x b :=
  le_trans h (by split <;> simp [*])

private theorem Small.add {v : Emb K} {x y : K} {a b : ℝ}
    (hx : Small v x a) (hy : Small v y b) : Small v (x+y) (a+b) := by
  unfold Small at *
  split
  · rename_i hv
    rw [ite_eq_left hv] at hx hy
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [ite_eq_right hv] at hx hy
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)

private theorem Small.mul {v : Emb K} {x y : K} {a b : ℝ}
    (hx : Small v x a) (hy : Small v y b) : Small v (x*y) (a*b) := by
  unfold Small at *
  rw [map_mul]
  exact (mul_le_mul hx hy (v.abv.nonneg _) ((v.abv.nonneg _).trans hx)).trans
    (by split <;> simp)

section Cover

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] [Properties K]

private theorem cover {c : Emb K → K} (h : Simple c) :
    ∃ z : K, ∀ v, Small v (c v - z) 5 := by
  obtain ⟨s, hs, hf⟩ := h.factors
  let F := IntermediateField.adjoin ℚ (s ∪ Set.range c)
  have := (hs.union h.finite).to_subtype
  have : NumberField F :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_adjoin
        (fun x _ => Algebra.IsIntegral.isIntegral _) }
  let f := algebraMap F K
  let p (v : Emb K) := (v.comap f).place
  choose l hl using (Emb.place_surjective.comp (Emb.comap_surjective f) :
    Function.Surjective p)
  let d (v : Place F) : F :=
    ⟨c (l v), IntermediateField.subset_adjoin ℚ _ (.inr ⟨_, rfl⟩)⟩
  have hp (v) (x) : (p v).abv x = v.abv (f x) := by
    rw [Emb.place_abv, Emb.abv_comap]
  have hd (v) : f (d (p v)) = c v := by
    change c (l (p v)) = _
    apply hf
    intro x hx
    let y : F := ⟨x, IntermediateField.subset_adjoin ℚ _ (.inl hx)⟩
    change (l (p v)).abv (f y) = v.abv (f y)
    rw [← hp, ← hp, show p (l (p v)) = p v from hl _]
  obtain ⟨a, b, ha, hb⟩ := split_places d
    ((h.finite.preimage (f.injective.injOn)).subset (by
      rintro _ ⟨v, rfl⟩
      exact ⟨l v, rfl⟩))
  obtain ⟨z, hf, hi⟩ := Properties.round (f a - f b)
  refine ⟨f b + z, fun v => ?_⟩
  have he : (p v).base = v.base := by simp [p]
  unfold Small
  split
  · rename_i hv
    specialize ha _ (he.trans hv)
    rw [hp, map_sub, hd] at ha
    rw [show c v - (f b + z) = (c v - f a) + ((f a - f b) - z) by ring]
    exact (v.abv.add_le ..).trans ((add_le_add ha (hi v hv)).trans (by norm_num))
  · rename_i hv
    specialize hb (p v) (he.symm ▸ hv)
    rw [hp, map_sub, hd] at hb
    rw [← sub_sub, sub_eq_add_neg _ z]
    exact (v.isNonarchimedean hv ..).trans <| max_le hb (by simpa using hf v hv)

end Cover

open Matrix

variable {I : Type} {J : Type*} [Fintype I]

private theorem rank_add_le (A B : Matrix J I K) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem log_two : log 2 ≤ 1 := by
  rw [log_le_iff_le_exp (by norm_num)]
  linarith [add_one_le_exp 1]

private theorem five_le : 5 ≤ exp 3 := by
  rw [show (3:ℝ) = 2+1 by norm_num, exp_add]
  nlinarith [add_one_le_exp 2, add_one_le_exp 1]

section Patch

-- Write small integral numbers with few small integral digits.
private theorem digit_step [CharZero K] [Properties K]
    {T H : ℝ} (hT : 0 ≤ T) (hH : 6 ≤ H) :
    ∃ b : K, ∀ y : K, (∀ v, Small v y (exp (H+T))) →
      ∃ z, (∀ v, Small v z (exp H)) ∧
        ∀ v, Small v (y-b*z) (exp (T+6)) := by
  let n := ⌈2 * exp T⌉
  have h1 : 2 * exp T ≤ n := Int.le_ceil _
  have h0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h1
  have h2 : (n:ℝ) ≤ 3 * exp T := by
    linarith [one_le_exp hT, show (n:ℝ) < _ from Int.ceil_lt_add_one (2 * exp T)]
  have he : 12 ≤ exp 6 := by
    rw [show (6:ℝ) = 3+3 by norm_num, exp_add]
    nlinarith [add_one_le_exp 3]
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨z, hf, hi⟩ := Properties.round (y/n)
  have hb (v : Emb K) (hv : v.base = none) : v.abv n = n := by
    rw [v.abv_intCast_of_base hv, abs_of_pos h0]
  refine ⟨z, fun v => ?_, fun v => ?_⟩
  · specialize hy v
    unfold Small at *
    split
    · rename_i hv
      rw [ite_eq_left hv, exp_add] at hy
      have ha : v.abv (y/n) ≤ exp H / 2 := by
        rw [map_div₀, hb v hv, div_le_iff₀ h0]
        linarith [mul_le_mul_of_nonneg_left h1 (exp_pos H).le]
      have h := v.abv.add_le (y/n) (-(y/n-z))
      rw [← sub_eq_add_neg, sub_sub_cancel, AbsoluteValue.map_neg] at h
      exact h.trans ((add_le_add ha (hi v hv)).trans
        (by linarith [exp_le_exp.mpr hH]))
    · exact hf v ‹_›
  · specialize hy v
    unfold Small at *
    split
    · rename_i hv
      have hn : (n:K) ≠ 0 := Int.cast_ne_zero.mpr (by exact_mod_cast h0.ne')
      rw [show y-n*z = n*(y/n-z) by field_simp, map_mul, hb v hv, exp_add]
      exact (mul_le_mul h2 (hi v hv) (v.abv.nonneg _) (by positivity)).trans
        (by linarith [mul_le_mul_of_nonneg_left he (exp_pos T).le])
    · rename_i hv
      have hna := v.isNonarchimedean hv
      rw [ite_eq_right hv] at hy
      rw [sub_eq_add_neg]
      refine (hna ..).trans (max_le hy ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      have hn : v.abv (n : K) ≤ 1 :=
        hna.apply_intCast_le_one (by simp) (map_one _) (AbsoluteValue.map_neg _)
      exact (mul_le_of_le_one_left (v.abv.nonneg _) hn).trans (hf v hv)

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] [Properties K]

-- Patch an outer product with integral second factor, one digit at a time.
private theorem digits {m : ℕ} (hm : 0 < m) {T : ℝ} (hT : 0 ≤ T)
    {x : Emb K → J → K} (hx : Simple x)
    {y : I → K} (hy : ∀ v i, Small v (y i) (exp (m*T + 6))) :
    ∃ M : Matrix J I K, M.rank ≤ m ∧
      ∀ v j i, Small v (x v j * y i - M j i) (m * (5 * exp (T+6))) := by
  induction m, hm using Nat.le_induction generalizing x y
  · choose z hz using fun j => cover (hx.comp (fun f => f j))
    refine ⟨vecMulVec z y, rank_vecMulVec_le .., fun v j i => ?_⟩
    rw [vecMulVec_apply, ← sub_mul, Nat.cast_one, one_mul]
    exact (hz j v).mul (by simpa using hy v i)
  · rename_i m hm ih
    choose z hz using fun j => cover (hx.comp (fun f => f j))
    obtain ⟨b, hb⟩ := digit_step (K := K) hT (show 6 ≤ m*T + 6 by
      linarith [show 0 ≤ m*T by positivity])
    choose y' hy' hd using fun i => hb (y i) (fun v => by
      rw [show m*T + 6 + T = (m.succ:ℝ)*T + 6 by push_cast; ring]
      exact hy v i)
    obtain ⟨M, hM, hM'⟩ := ih (hx.comp (fun f j => f j * b)) (fun v i => hy' i v)
    refine ⟨M + vecMulVec z (fun i => y i - b*y' i),
      (rank_add_le ..).trans (Nat.add_le_add hM (rank_vecMulVec_le ..)), fun v j i => ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, Matrix.add_apply, vecMulVec_apply,
      show x v j * y i - (M j i + z j * (y i - b*y' i)) =
      (x v j * b * y' i - M j i) + (x v j - z j)*(y i - b*y' i) by ring]
    exact (hM' v j i).add ((hz j v).mul (hd i v))

-- Here the first outer factor, rather than second, is bounded. The
-- second has an adelic upper bound E. We globalize that factor,
-- then shift a scalar across and invoke digits.
private theorem patch {m : ℕ} (hm : 0 < m) {T : ℝ} (hT : 0 ≤ T)
    {x : Emb K → J → K} (hx : Simple x)
    {y : Emb K → I → K} (hy : Simple y)
    {E : Emb K → ℝ} (hE : Emb.light E) (hE0 : ∀ v, 0 ≤ E v)
    (hm' : Emb.mean K E ≤ m*T)
    (hx' : ∀ (v : Emb K) j, v.abv (x v j) ≤ 1)
    (hy' : ∀ (v : Emb K) i, v.abv (y v i) ≤ exp (E v + v.arch 1)) :
    ∃ M : Matrix J I K, M.rank ≤ m ∧
      ∀ v j i, Small v (x v j * y v i - M j i) (m * exp (T+10)) := by
  choose z hz using fun i => cover (hy.comp (fun f => f i))
  have hh : affineHeight z ≤ m*T + 4 := by
    apply le_trans (Emb.affineHeight_le (Set.finite_range z)
      (hE.add (Emb.light_arch 4))
      (fun v => add_nonneg (hE0 v) (v.arch_nonneg (by norm_num))) ?_)
    · rw [Emb.mean_add, Emb.mean_arch]
      linarith
    · intro v i
      have hy3 : v.abv (y v i) ≤ exp (E v + v.arch 3) :=
        (hy' v i).trans (exp_le_exp.mpr (by gcongr; exact v.arch_mono (by norm_num)))
      have hd := (small_exp.mp ((hz i v).mono five_le)).trans
        (exp_le_exp.mpr (le_add_of_nonneg_left (hE0 v)))
      have ha := v.abv_sub_le hy3 hd
      rw [sub_sub_cancel] at ha
      exact ha.trans (exp_le_exp.mpr (by
        rw [show (4:ℝ) = 1+3 by norm_num, v.arch_add]
        linarith [v.arch_mono log_two]))
  obtain ⟨a, ha, ha'⟩ := Properties.box z
  obtain ⟨M, hM, hM'⟩ := digits hm hT (hx.comp (fun f j => f j / a)) (y := fun i => a*z i)
    (fun v i => small_exp.mpr <| (ha' v i).trans
      (exp_le_exp.mpr (v.arch_mono (by linarith))))
  refine ⟨_, hM, fun v j i => ?_⟩
  have hx1 : Small v (x v j) 1 := by unfold Small; simpa using hx' v j
  have h := (hM' v j i).add (hx1.mul (hz i v))
  rw [show x v j / a * (a * z i) - M j i + x v j * (y v i - z i)
    = x v j * y v i - M j i by field_simp; ring] at h
  apply h.mono
  rw [show T + 10 = T + 6 + 4 by ring, exp_add (T+6)]
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : 10 ≤ exp 4 := by
    rw [show (4:ℝ) = 3+1 by norm_num, exp_add]
    nlinarith only [five_le, add_one_le_exp 1]
  have hme := one_le_mul_of_one_le_of_one_le hm1 (one_le_exp (show 0 ≤ T+6 by linarith))
  linarith only [hme, mul_le_mul_of_nonneg_left he (zero_le_one.trans hme)]

end Patch

-- Local row-pivots.
private theorem argmax {A : Type*} {f : Emb K → A} (hf : Simple f)
    {L : Type*} [Finite L] [Nonempty L] (x : A → L → K) :
    ∃ g : Emb K → L, Simple (fun v => (f v, g v)) ∧
      ∀ (v : Emb K) (l : L), v.abv (x (f v) l) ≤ v.abv (x (f v) (g v)) := by
  let := Fintype.ofFinite L
  choose k hk using fun r : L → ℝ => Finite.exists_max r
  let r (v : Emb K) (l : L) := v.abv (x (f v) l)
  refine ⟨fun v => k (r v), ⟨?_, ?_⟩, fun v l => hk (r v) l⟩
  · exact (hf.finite.prod (Set.finite_univ (α := L))).subset (by
      rintro _ ⟨v, rfl⟩; exact ⟨⟨_, rfl⟩, trivial⟩)
  · obtain ⟨s, hs, hf'⟩ := hf.factors
    refine ⟨_, hs.union ((hf.finite.prod (Set.finite_univ (α := L))).image
      (Function.uncurry x)), fun v w h => ?_⟩
    have he := hf' v w (fun a ha => h a (.inl ha))
    have hr : r v = r w := by
      funext l
      dsimp [r]
      rw [he]
      exact h _ (.inr ⟨(f w, l), ⟨⟨_, rfl⟩, trivial⟩, rfl⟩)
    simp only [he, hr]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {f : V →ₗ[K] (J → K)}

section Iterate

private def potential (f : V →ₗ[K] (J → K)) (b : Emb K → Basis I K V) (v : Emb K) :=
  logDet v (test v f) (b v) + finrank K V * v.arch (log (finrank K V))

variable [Finite J]

private theorem potential_nn {b : Emb K → Basis I K V} {v : Emb K}
    (hb : Pivot f (b v)) : 0 ≤ potential f b v := by
  rw [potential, ← arch_emb]
  exact hb.logDet_lower v

private theorem local_step {b : Emb K → Basis I K V} (hs : Simple b) (hb : ∀ v, Pivot f (b v))
    (hf : Function.Injective f) :
    ∃ a : Emb K → Basis I K V, Simple a ∧ (∀ v, Pivot f (a v)) ∧
    ∃ E : Emb K → ℝ, (∀ v, 0 ≤ E v) ∧
      (∀ v, potential f a v + E v = potential f b v) ∧
      (∀ (v : Emb K) i j, v.abv (f (b v i) j) ≤ exp (E v)) ∧
    ∃ x : Emb K → J → K, ∃ y : Emb K → I → K,
      Simple x ∧ Simple y ∧ (∀ (v : Emb K) j, v.abv (x v j) ≤ 1) ∧
      (∀ (v : Emb K) i, v.abv (y v i) ≤ exp (E v + v.arch 1)) ∧
      ∀ v i j, f (b v i) j - f (a v i) j = x v j * y v i := by
  cases isEmpty_or_nonempty (I × J)
  · exact ⟨_, hs, hb, 0, fun _ => le_rfl, fun _ => add_zero _, fun _ i j => isEmptyElim (i, j),
      _, _, hs.comp (fun _ _ => 0), hs.comp (fun _ _ => 0),
      by simp, fun _ _ => by rw [map_zero]; positivity, fun _ i j => isEmptyElim (i, j)⟩
  obtain ⟨p, hp, hmax⟩ := argmax hs (fun b (ij : I × J) => f (b ij.1) ij.2)
  let P (v) := f (b v (p v).1) (p v).2
  have hP (v : Emb K) : 1 ≤ v.abv (P v) := by
    obtain ⟨j, hj⟩ := hb v (p v).1
    simpa [hj] using hmax v ((p v).1, j)
  have hne (v) : f (b v (p v).1) (p v).2 ≠ 0 := by
    intro h
    have h₁ := hP v
    rw [show P v = 0 from h, map_zero] at h₁
    exact not_le.mpr zero_lt_one h₁
  choose! exch hex using fun (c : Basis I K V) (i : I) (j : J) (hc : Pivot f c)
      (hne : f (c i) j ≠ 0) => hc.exchange hne
  let a (v) := exch (b v) (p v).1 (p v).2
  have ha (v) := hex (b v) (p v).1 (p v).2 (hb v) (hne v)
  let E (v : Emb K) := log (v.abv (P v))
  have hpos (v) := zero_lt_one.trans_le (hP v)
  have he (v) : exp (E v) = v.abv (P v) := exp_log (hpos v)
  have hl (v : Emb K) (i) (j) : v.abv (f (b v i) j) ≤ exp (E v) := by
    rw [he]
    exact hmax v (i, j)
  refine ⟨a, hp.comp (fun t => exch t.1 t.2.1 t.2.2), fun v => (ha v).1, E,
    fun v => log_nonneg (hP v), ?_, hl, _, _,
    hp.comp (fun t j => f (t.1 t.2.1) j / f (t.1 t.2.1) t.2.2),
    hp.comp (fun t i => f (t.1 i) t.2.2 - (if i = t.2.1 then 1 else 0)),
    ?_, ?_, ?_⟩
  · intro v
    rw [potential, potential, ((good_test hf).isGauge v).logDet_change (b v) (a v),
      (ha v).2.2.2.1, map_inv₀, log_inv, abv_emb]
    unfold E P
    ring
  · intro v j
    rw [map_div₀]
    exact (div_le_one (hpos v)).mpr (hmax v ((p v).1, j))
  · intro v i
    rw [add_comm (E v)]
    refine (v.abv_sub_le (hl ..) ?_).trans (exp_le_exp.mpr (by
      linarith only [v.arch_mono log_two]))
    split
    · rw [map_one, he]
      exact hP v
    · rw [map_zero]
      positivity
  · intro v i j
    rw [← Pi.sub_apply, ← map_sub, (ha v).2.2.2.2,
      map_smul, Pi.smul_apply, smul_eq_mul]
    ring

variable [Properties K]

private theorem iterate (hf : Function.Injective f)
    {T : ℝ} (hT : 0 < T)
    {b : Emb K → Basis I K V} (hs : Simple b) (hb : ∀ v, Pivot f (b v))
    (hl : Emb.light (potential f b)) :
    ∃ (M : Matrix J I K) (r : ℕ), M.rank ≤ r ∧
      r * T ≤ 2 * Emb.mean K (potential f b) ∧
      ∃ L : Emb K → ℝ, Emb.light L ∧ (∀ v, 0 ≤ L v) ∧ Emb.mean K L ≤ T ∧
        ∀ (v : Emb K) i j, v.abv (f (b v i) j - M j i) ≤
          exp (L v) + v.arch (r * exp (T+10)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Emb.mean K (potential f b) / T)
  rw [div_lt_iff₀ hT] at hN
  induction N generalizing b
  · exact False.elim ((Emb.mean_nonneg hl (fun v => potential_nn (hb v))).not_gt
      (by simpa using hN))
  rename_i N ih
  obtain ⟨a, hs', ha, E, hE, he, hd, x, y, hx, hy, hx', hy', hxy⟩ :=
    local_step hs hb hf
  have hl' : Emb.light (potential f a) :=
    Emb.light_squeeze Emb.light_zero hl (fun v => potential_nn (ha v))
      (fun v => by linarith only [he v, hE v])
  have hEl : Emb.light E := by
    rw [show E = fun v => potential f b v - potential f a v by
      funext v; linarith only [he v]]
    exact hl.sub hl'
  by_cases h : Emb.mean K E ≤ T
  · have := Emb.mean_nonneg hl (fun v => potential_nn (hb v))
    exact ⟨0, 0, by simp, by simp [this], E, hEl, hE, h, by simpa using hd⟩
  rw [not_le] at h
  have he' := congrArg (Emb.mean K) (funext he)
  rw [Emb.mean_add] at he'
  obtain ⟨M, r, hr, hr', L, hL, hL0, hL', hM⟩ := ih hs' ha hl' (by
    push_cast at hN
    linarith only [he', hN, h])
  let m := ⌈Emb.mean K E / T⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos (hT.trans h) hT)
  obtain ⟨P, hp, hp'⟩ := patch hm hT.le hx hy hEl hE
    ((div_le_iff₀ hT).mp (Nat.le_ceil _)) hx' hy'
  refine ⟨M+P, r+m, (rank_add_le ..).trans (Nat.add_le_add hr hp), ?_, L, hL, hL0, hL', ?_⟩
  · have hceil : (m - 1 : ℝ) * T < Emb.mean K E :=
      (lt_div_iff₀ hT).mp (sub_lt_iff_lt_add.mpr <|
        Nat.ceil_lt_add_one (div_pos (hT.trans h) hT).le)
    push_cast
    linarith only [hceil, h, hr', he']
  · intro v i j
    specialize hM v i j
    specialize hp' v j i
    rw [Matrix.add_apply, show f (b v i) j - (M j i + P j i) =
        (f (a v i) j - M j i) + (x v j * y v i - P j i) by rw [← hxy]; ring]
    by_cases hv : v.base = none
    · simp only [Small, Emb.arch, hv, ite_true] at hp' hM ⊢
      rw [Nat.cast_add, add_mul, ← add_assoc]
      exact (v.abv.add_le ..).trans (add_le_add hM hp')
    · simp only [Small, Emb.arch, ite_eq_right hv, add_zero] at hp' hM ⊢
      exact (v.isNonarchimedean hv ..).trans <|
        max_le hM (hp'.trans (one_le_exp (hL0 v)))

private theorem restricted {b : Basis I K V} (hb : Pivot f b)
    {S R : Type*} [Fintype S] [Fintype R]
    (t : R → J) (k : S → I)
    {ε H : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
    (hc : cost (fun v : Emb K => test v f) ≤ finrank K V * H) :
    ∃ B : Matrix R S K,
      (B - .of (fun r s => f (b (k s)) (t r))).rank ≤ ε * finrank K V ∧
      affineHeight (fun rs : R × S => B rs.1 rs.2) ≤
        20 * (H + log ((finrank K V : ℝ) + 1) + 1) / ε := by
  let n : ℝ := finrank K V
  have hn : 0 ≤ n := by positivity
  have hn' : 0 ≤ log (n+1) := log_nonneg (by linarith)
  have hn'' : log n ≤ log (n+1) := by
    rcases hn.eq_or_lt with h|h
    · rw [← h, log_zero]; exact log_nonneg (by norm_num)
    · exact log_le_log h (by linarith)
  let U := (H + log (n+1) + 1) / ε
  have hU : 0 < U := by positivity
  let T := 2*U
  have hT : 0 < T := by positivity
  have hg : Good _ := good_test (P := Emb K) hb.injective
  have hl : Emb.light (potential f (fun _ => b)) :=
    Emb.light.add (hg.light_logDet b) ((Emb.light_arch _).const_mul _)
  have hs : Simple (fun _ : Emb K => b) :=
    ⟨Set.finite_range_const, ∅, Set.finite_empty, fun _ _ _ => rfl⟩
  obtain ⟨M, r, hr, hbudget, L, hL, hL0, hL', hM⟩ :=
    iterate hb.injective hT hs (fun _ => hb) hl
  have hr' : (r:ℝ) ≤ ε*n := by
    unfold potential at hbudget
    rw [Emb.mean_add, Emb.mean_const_mul, Emb.mean_arch, ← mean_emb, ← hg.cost_eq] at hbudget
    apply le_of_mul_le_mul_right _ hT
    apply hbudget.trans
    rw [show ε*n*T = 2*(n*H+n*(log (n+1)+1)) by dsimp [T, U]; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hc
      (mul_le_mul_of_nonneg_left (by exact hn''.trans (by linarith)) hn)) (by norm_num)
  let A := Matrix.of (fun i j => f (b (k j)) (t i))
  refine ⟨A - M.submatrix t k, ?_, ?_⟩
  · change (↑(A - _ - A).rank : ℝ) ≤ _
    apply le_trans _ hr'
    apply Nat.cast_le.mpr
    rw [show A - M.submatrix t k - A = M.submatrix t k * (-1 : Matrix S S K) by
      rw [Matrix.mul_neg, Matrix.mul_one]; abel]
    exact (rank_mul_le_left ..).trans ((rank_submatrix_le ..).trans hr)
  · let D := T+10+log (n+1)
    refine le_trans (Emb.affineHeight_le (Set.finite_range _) (hL.add (Emb.light_arch D))
      (fun v => add_nonneg (hL0 v) (v.arch_nonneg (by positivity))) ?_) ?_
    · intro v ij
      refine (hM v (k ij.2) (t ij.1)).trans ?_
      by_cases hv : v.base = none
      · simp only [Emb.arch, ite_eq_left hv, D]
        rw [exp_add (L v), exp_add (T+10), exp_log (by positivity)]
        have h1 : exp (L v) ≤ exp (L v) * exp (T+10) :=
          le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
        have hrn : (r:ℝ) ≤ exp (L v)*n := hr'.trans (by
          gcongr; exact hε'.trans (one_le_exp (hL0 v)))
        linarith only [h1, mul_le_mul_of_nonneg_right hrn (exp_pos (T+10)).le]
      · simp [Emb.arch, hv]
    · rw [Emb.mean_add, Emb.mean_arch, mul_div_assoc]
      change _ ≤ 20 * U
      have hub : H + log (n+1) + 1 ≤ U :=
        le_div_self (by positivity) hε hε'
      dsimp [D]
      have he : T = 2*U := rfl
      linarith only [he, hub, hn', hH, hL']

end Iterate

variable {S R : Type*} [Fintype S] [Fintype R]

private theorem pair_test (p : V →ₗ[K] (S → K)) (q : V →ₗ[K] (R → K))
    (hinj : ∀ x, p x = 0 → q x = 0 → x = 0) :
    ∃ g : V →ₗ[K] (S ⊕ R → K), (∀ x, g x = Sum.elim (p x) (q x)) ∧
      Function.Injective g ∧
      (fun v : Emb K => fun x => max (sup v (p x)) (sup v (q x))) =
      (fun v => test v g) := by
  let g : V →ₗ[K] (S ⊕ R → K) := {
    toFun x := Sum.elim (p x) (q x)
    map_add' x y := by rw [map_add, map_add]; funext i; cases i <;> rfl
    map_smul' c x := by rw [map_smul, map_smul]; funext i; cases i <;> rfl
  }
  refine ⟨g, fun _ => rfl, (injective_iff_map_eq_zero _).mpr fun x h => hinj x
    (funext fun s => congrFun h (.inl s)) (funext fun r => congrFun h (.inr r)), ?_⟩
  funext v x
  exact le_antisymm (max_le
    (sup_le (sup_nonneg ..) fun s => le_sup v (g x) (.inl s))
    (sup_le (sup_nonneg ..) fun r => le_sup v (g x) (.inr r)))
    (sup_le ((sup_nonneg ..).trans (le_max_left ..)) (by
      rintro (s|r)
      · exact (le_sup v (p x) s).trans (le_max_left ..)
      · exact (le_sup v (q x) r).trans (le_max_right ..)))

/-- Clipping for a linear relation. The matrix of a true section admits
a low-rank correction yielding a matrix of small joint height. -/
theorem graph [Properties K] [FiniteDimensional K V]
    (p : V →ₗ[K] (S → K)) (q : V →ₗ[K] (R → K))
    (hp : Function.Surjective p) (hinj : ∀ x, p x = 0 → q x = 0 → x = 0)
    {ε H : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
    (hc : cost (fun v : Emb K => fun x => max (sup v (p x)) (sup v (q x))) ≤
      finrank K V * H) :
    ∃ A B : Matrix R S K,
      (∀ x, ∃ y, p y = x ∧ q y = A.mulVec x) ∧
      (B - A).rank ≤ ε * finrank K V ∧
      affineHeight (fun rs : R × S => B rs.1 rs.2) ≤
        20 * (H + log ((finrank K V : ℝ) + 1) + 1) / ε := by
  obtain ⟨g, hg, hgi, he⟩ := pair_test p q hinj
  rw [he] at hc
  obtain ⟨b, hb, h⟩ := exists_pivot_with (Module.finBasis K V) hgi Sum.inl
    (by simp only [hg, Sum.elim_inl]; exact hp)
  choose k hk using h
  simp only [hg, Sum.elim_inl] at hk
  have hi : Function.Injective k := by
    intro s t hst
    obtain ⟨x, hx⟩ := hp (Pi.single t 1)
    by_contra hne
    have ha : p x s = p x t := by rw [hk, hk, hst]
    simp [hx, hne] at ha
  obtain ⟨B, hr, hd⟩ := restricted hb Sum.inr k hε hε' hH hc
  refine ⟨_, _, fun x => ⟨∑ s, x s • b (k s), ?_, ?_⟩, hr, hd⟩
  · ext s
    rw [hk]
    simp [Finsupp.single_apply, hi.eq_iff]
  · ext r
    simp [mulVec, dotProduct, hg, mul_comm]

/-- Bounding the cost of a graph by column heights. -/
theorem matrix_cost_le (A : Matrix R S K) {H : ℝ}
    (hcol : ∀ s, affineHeight (fun r => A r s) ≤ H) :
    cost (fun v : Emb K => fun x => max (sup v x) (sup v (A.mulVec x))) ≤
      finrank K (S → K) * H := by
  obtain ⟨g, hg, hgi, he⟩ := pair_test LinearMap.id A.mulVecLin (fun _ h _ => h)
  simp only [LinearMap.id_apply, mulVecLin_apply] at hg he
  rw [he, Module.finrank_fintype_fun_eq_card]
  let b := Pi.basisFun K S
  refine ((good_test hgi).cost_le_sum_height b).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => H) (fun s _ => ?_)).trans (by simp)
  rw [height_test_emb]
  apply le_trans _ (hcol s)
  have hs := Set.finite_range (fun r => A r s)
  rw [← Emb.mean_logsAff hs]
  apply Emb.projectiveHeight_le (Set.finite_range _) ((map_ne_zero_iff g hgi).mpr (b.ne_zero s))
    (Emb.light_logsAff hs)
  rintro v (t | r)
  · rw [hg, Sum.elim_inl]
    simp [b, Pi.single_apply]
    split
    · exact one_le_exp (v.logsAff_nonneg hs)
    · positivity
  · simpa [hg, b] using v.abv_le_exp_logsAff hs r

variable [Properties K]

theorem columns (A : Matrix R S K)
    {ε H : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
    (hcol : ∀ s, affineHeight (fun r => A r s) ≤ H) :
    ∃ B : Matrix R S K, (B - A).rank ≤ ε * Fintype.card S ∧
      affineHeight (fun rs : R × S => B rs.1 rs.2) ≤
        20 * (H + log ((Fintype.card S : ℝ) + 1) + 1) / ε := by
  obtain ⟨C, B, h, hr, hd⟩ := graph LinearMap.id A.mulVecLin (fun x => ⟨x, rfl⟩)
    (fun _ e _ => e) hε hε' hH (by
      simp only [LinearMap.id_apply, mulVecLin_apply]; exact matrix_cost_le A hcol)
  simp only [LinearMap.id_apply, mulVecLin_apply, exists_eq_left] at h
  rw [Matrix.ext_of_mulVec_single fun _ => h _, ← Module.finrank_fintype_fun_eq_card K]
  exact ⟨B, hr, hd⟩

theorem right_inverse [DecidableEq R] (A : Matrix R S K)
    (ha : Function.Surjective A.mulVec)
    {ε H : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
    (hcol : ∀ s, affineHeight (fun r => A r s) ≤ H) :
    ∃ B : Matrix S R K, (1 - A * B).rank ≤ ε * Fintype.card S ∧
      affineHeight (fun rs : S × R => B rs.1 rs.2) ≤
        20 * (H + log ((Fintype.card S : ℝ) + 1) + 1) / ε := by
  obtain ⟨C, B, h, hr, hd⟩ := graph A.mulVecLin LinearMap.id ha (fun _ _ h => h)
    hε hε' hH (by
      simp only [LinearMap.id_apply, mulVecLin_apply]
      conv => lhs; arg 1; ext v x; rw [max_comm]
      exact matrix_cost_le A hcol)
  have he : A * C = 1 := by
    apply ext_of_mulVec_single
    intro i
    obtain ⟨y, hy, hc⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← hc, one_mulVec]
    exact hy
  rw [← Module.finrank_fintype_fun_eq_card K]
  refine ⟨B, le_trans (Nat.cast_le.mpr ?_) hr, hd⟩
  rw [show 1 - A * B = (-A) * (B-C) by rw [Matrix.neg_mul, Matrix.mul_sub, he]; abel]
  exact rank_mul_le_right ..

end Clipping

end OAI.NumberTheory.Transcendence.Arith.Gauge
