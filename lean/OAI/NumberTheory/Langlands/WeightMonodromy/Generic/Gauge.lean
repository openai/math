module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Depth
import OAI.NumberTheory.Langlands.CompletelySplitBasic
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-!
# Testing depth by powers of the rational prime
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {q : Nat.Primes}

def AtLeast (q : Nat.Primes) (x : E) (j : ℤ) : Prop :=
  ∀ w : FinPlace E, w.p = q → w.toPlace.abv x ≤ (q.val : ℝ)^(-j)

lemma abv_q (w : FinPlace E) (h : w.p = q) : w.toPlace.abv (q.val : E) = (q.val : ℝ)⁻¹ :=
  h ▸ w.abv_p

lemma abv_else (w : FinPlace E) (h : w.p ≠ q) : w.toPlace.abv (q.val : E) = 1 := by
  refine le_antisymm ?_ (not_lt.mp ?_)
  · exact_mod_cast w.abv_int_le_one q.val
  rw [← map_natCast (algebraMap (NumberField.RingOfIntegers E) E)]
  rw [w.abv_int_lt_one_iff,w.natCast_mem,Nat.prime_dvd_prime_iff_eq w.p.property q.property]
  exact fun e => h (Subtype.ext e)

lemma integral_iff {x : E} :
    IsIntegral ℤ x ↔ ∀ w : FinPlace E, w.toPlace.abv x ≤ 1 := by
  refine ⟨fun h w => w.abv_int_le_one ⟨x,h⟩,fun h => ?_⟩
  obtain ⟨y,rfl⟩ := FinPlace.integral_of_forall x h
  exact y.property

variable {x : E}

lemma AtLeast.integral_div (h : IsIntegral ℤ x) (k : ℕ) :
    IsIntegral ℤ (x / (q.val : E)^k) ↔ AtLeast q x k := by
  have pos : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  simp only [integral_iff,map_div₀,map_pow]
  constructor
  · intro a w eq
    specialize a w
    rw [abv_q w eq,div_le_one (by positivity),inv_pow] at a
    simpa using a
  · intro a w
    by_cases eq : w.p = q
    · rw [abv_q w eq,div_le_one (by positivity),inv_pow]
      simpa using a w eq
    · rw [abv_else w eq,one_pow,div_one]
      exact integral_iff.mp h w

lemma atLeast_shift (b : ℕ) (j : ℤ) :
    AtLeast q ((q.val : E)^b * x) j ↔ AtLeast q x (j-b) := by
  have pos : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  refine forall₂_congr fun w h => ?_
  rw [map_mul,map_pow,abv_q w h,inv_pow,inv_mul_le_iff₀ (by positivity),
    neg_sub,sub_eq_add_neg,zpow_add₀ pos.ne',zpow_natCast]

lemma push_all {P : FinPlace E → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v in powerSavingPlaces F, ∀ w, w.p = v.p → P w := by
  have a : ∀ᶠ q : Nat.Primes in cofinite, ∀ w, w.p = q → P w := by
    rw [eventually_cofinite] at *
    refine (h.image FinPlace.p).subset fun q hq => ?_
    change ¬∀ w, _ at hq
    push Not at hq
    obtain ⟨w,rfl,hq⟩ := hq
    exact ⟨w,hq,rfl⟩
  exact FinPlace.tendsto_powerSaving.eventually (powerSaving_le_cofinite a)

lemma units {γ : E} (h : γ ≠ 0) :
    ∀ᶠ v in powerSavingPlaces F, ∀ (x : E) j, AtLeast v.p (γ * x) j ↔ AtLeast v.p x j := by
  filter_upwards [push_all (Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one h))]
    with v hv x j
  exact forall₂_congr fun w e => by rw [map_mul,hv w e,one_mul]

open WithZero WithZeroMulInt in
private lemma discrete (w : FinPlace E) (hw : w.absRamIdx = 1) (h : x ≠ 0) :
    ∃ k : ℤ, w.toPlace.abv x = (w.p.val : ℝ)^k := by
  have sc := w.scale_pow
  rw [hw,pow_one] at sc
  refine ⟨log (w.valuation E x),?_⟩
  conv => lhs; rw [w.abv_eq, ← exp_log ((map_ne_zero (w.valuation E)).mpr h),
    toNNReal_neg_apply _ exp_ne_zero]
  simp [sc]
  rfl

lemma hit_depth {j : ℤ} (lo : AtLeast q x j) (hi : ¬AtLeast q x (j+1))
    (h : ∀ w : FinPlace E, w.p = q → w.absRamIdx = 1) :
    Depth q x (j : WithTop ℤ) := by
  have gt : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  unfold AtLeast at hi
  push Not at hi
  obtain ⟨w,rfl,hi⟩ := hi
  obtain ⟨k,hk⟩ := discrete w (h w rfl) (show x ≠ 0 by
    rintro rfl
    rw [map_zero] at hi
    exact hi.not_ge (by positivity))
  refine ⟨lo, w, rfl, le_antisymm (lo w rfl) ?_⟩
  rw [hk] at hi ⊢
  have hm := zpow_right_strictMono₀ gt
  apply hm.monotone
  have := hm.lt_iff_lt.mp hi
  omega

lemma Depth.unique {i j} (a : Depth q x i) (b : Depth q x j) : i = j := by
  have gt : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have no (k : ℤ) (h : Depth q x ⊤) (g : Depth q x (k : WithTop ℤ)) : False := by
    change x=0 at h
    obtain ⟨-,w,-,e⟩ := g
    rw [h,map_zero] at e
    exact (show 0 < (q.val : ℝ)^(-k) by positivity).ne e
  induction i <;> induction j
  · rfl
  · exact (no _ a b).elim
  · exact (no _ b a).elim
  rename_i i j
  obtain ⟨a,w,h,e⟩ := a
  obtain ⟨b,y,g,d⟩ := b
  have eq := le_antisymm (e.symm.trans_le (b _ h)) (d.symm.trans_le (a _ g))
  rw [neg_inj.mp ((zpow_right_strictMono₀ gt).injective eq)]

variable {S : Set (FinPlace F)} {t : FinPlace F → E}

lemma CommonDepth.unique {i j} (a : CommonDepth S t i) (b : CommonDepth S t j)
    (h : ∃ᶠ v in powerSavingPlaces F, v ∈ S) : i = j := by
  obtain ⟨_,hv,m,n⟩ := (h.and_eventually (a.and b)).exists
  exact (m hv).unique (n hv)

lemma finite_depth {b : ℕ}
    (pass : ∀ᶠ v in powerSavingPlaces F, v ∈ S → AtLeast v.p (t v) (-b))
    (fail : ∃ᶠ v in powerSavingPlaces F, v ∈ S ∧ ¬AtLeast v.p (t v) b)
    (polar : ∀ k : ℕ, 0 < k → ∃ m : Bool, ∀ᶠ v in powerSavingPlaces F,
      v ∈ S → (AtLeast v.p (t v) (k-b) ↔ m)) :
    ∃ j : ℤ, CommonDepth S t j := by
  classical
  let P (k : ℕ) := ∀ᶠ v in powerSavingPlaces F, v ∈ S → AtLeast v.p (t v) (k-b)
  have p0 : P 0 := by simpa [P] using pass
  have pn : ∃ k, ¬ P k := by
    refine ⟨b+b,fun p => ?_⟩
    simp only [P,Nat.cast_add,add_sub_cancel_right] at p
    obtain ⟨_,⟨hv,hn⟩,hp⟩ := (fail.and_eventually p).exists
    exact hn (hp hv)
  have n := Nat.find_spec pn
  rcases hx : Nat.find pn with _ | k
  · exact (n (hx.symm ▸ p0)).elim
  have lo := not_not.mp (Nat.find_min pn (m:=k) (by omega))
  obtain ⟨m,hi⟩ := polar (k+1) (by omega)
  have neg : ¬m := by
    rw [hx] at n
    exact fun h => n (hi.mono fun _ hh hv => (hh hv).mpr h)
  refine ⟨k-b,?_⟩
  filter_upwards [lo,hi,push_all (FinPlace.eventually_absRamIdx E)] with v l h e hv
  refine hit_depth (l hv) ?_ e
  rw [show (k : ℤ)-b+1 = ↑(k+1 : ℕ)-b by omega,h hv]
  exact neg

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
