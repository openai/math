module

public import OAI.NumberTheory.Langlands.Tile.WordLoss
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Seed

/-!
# Gain from a denominator

For multiplication by x/q^l across two tile depths a and b,
assuming the small box at a contains [0,q] in scale and is
sent at infinity inside scale b:

* if integral, the gain is bounded;
* otherwise we get at least log q up to a constant (provided full
  word precision separates after clearing q).

Rather than estimating volumes in number fields here, we use the codec:
each set of global integers of size comparable to the scale is covered
by boundedly many translates of the patch.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands Combinatorics.Langlands SetTheory.Langlands

open Real _root_.NumberField Tile
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ}

public theorem patch_lift (c : Codec E K) (ha : a ≤ n) {v}
    (hv : v ∈ (word c ha).patch) :
    ∃ i : 𝓞 E, c.red n i = v ∧ house (i : E) ≤ 2*c.C*c.base^a := by
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := hv
  refine ⟨c.τ x - c.τ y, ?_,?_⟩
  · rw [map_sub]; rfl
  · exact (House.house_sub_le ..).trans ((add_le_add (c.house_τ _) (c.house_τ _)).trans
      (by rw [mul_assoc,two_mul]))

public theorem cover_patch (c : Codec E K) (ha : a ≤ n) (T : ℝ) :
    ∃ S : Set (Word K n), logSize S ≤ log (c.carryBound T) ∧
      ∀ i : 𝓞 E, house (i : E) ≤ T*c.base^a →
        c.red n i ∈ S + ((word c ha).patch : Set (Word K n)) := by
  let X := {i : 𝓞 E // house (i : E) ≤ T*c.base^a}
  let e (i : X) := c.τ (c.red a i) - i.val
  have few : Few (c.carryBound T) e := c.few_τ_red (fun i => i.2)
  refine ⟨(fun x => -c.red n x) '' Set.range e,
    (logSize_image_le _ _ few.finite).trans (log_nat_mono few.ncard_le), ?_⟩
  intro i hi
  refine ⟨_,⟨_,⟨⟨i,hi⟩,rfl⟩,rfl⟩,_,(word c ha).sec_mem_patch (c.red a i),?_⟩
  change -c.red n (c.τ (c.red a i) - i) + c.red n (c.τ (c.red a i)) = _
  rw [map_sub, neg_sub, sub_add_cancel]

public theorem tariff_upper (c : Codec E K) (ha : a ≤ n) (hb : b ≤ n)
    (x : 𝓞 E) (hx : house (x : E) * c.base^a ≤ c.base^b) :
    (word c ha).gain (word c hb) (c.red n x) ≤ log (c.carryBound (4*c.C)) := by
  obtain ⟨S,hS,cover⟩ := cover_patch c hb (4*c.C)
  rw [gain_eq, sub_le_iff_le_add]
  rw [Body.vol]
  refine le_trans (b := logSize (S + ((word c hb).patch : Set _))) ?_ ?_
  case refine_2 => exact (logSize_add_le ..).trans (add_le_add hS le_rfl)
  refine logSize_mono ?_ (Set.toFinite _)
  rintro _ ⟨_,⟨v,hv,rfl⟩,u,hu,rfl⟩
  obtain ⟨i,rfl,hi⟩ := patch_lift c ha hv
  obtain ⟨j,rfl,hj⟩ := patch_lift c hb hu
  dsimp only
  rw [← map_mul, ← map_add]
  refine cover _ ((house_add_le ..).trans ((add_le_add
    ((house_mul_le ..).trans (mul_le_mul_of_nonneg_left hi (house_nonneg _))) hj).trans ?_))
  change house (x:E) * _ + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hx c.C_pos.le]

private theorem power_multiplier {q : ℕ} (hq : q.Prime) {d : ℤ} (hd : d ≠ 0)
    (lt : d.natAbs < q) {l : ℕ} {x : E} (h : IsIntegral ℤ (q^l * x))
    (g : IsIntegral ℤ (d * x)) : IsIntegral ℤ x := by
  induction l generalizing x with
  | zero => simpa using h
  | succ l ih =>
    apply small_multiplier hq hd lt _ g
    rw [pow_succ,mul_assoc] at h
    apply ih h
    rw [mul_left_comm]
    exact (isIntegral_natCast _).mul g

private theorem apart (c : Codec E K) (hb : b ≤ n) {q l : ℕ} (hq : q.Prime)
    (x : 𝓞 E) (neg : ¬ IsIntegral ℤ ((x : E) / q^l))
    (space : 2*(house (x : E)*q + q^l*(2*c.C*c.base^b)) < c.base^n)
    (z : Word K n) (hz : (q : Word K n)^l*z = c.red n x)
    {i j : Fin q} {v u : Word K n} (hv : v ∈ (word c hb).patch) (hu : u ∈ (word c hb).patch)
    (h : z*i.val + v = z*j.val + u) :
    i = j := by
  obtain ⟨v',rfl,vb⟩ := patch_lift c hb hv
  obtain ⟨u',rfl,ub⟩ := patch_lift c hb hu
  have eqmod : c.red n (x*i.val+ q^l*v') = c.red n (x*j.val+ q^l*u') := by
    simp only [map_add, map_mul, map_pow, map_natCast, ← hz, mul_assoc, ← mul_add]
    rw [h]
  have house_nat (k : ℕ) : house (k : E) = k := by simpa using house_intCast (K:=E) k
  have bound (k : Fin q) (a : 𝓞 E) (ha : house (a : E) ≤ 2*c.C*c.base^b) :
      house (((x*k.val+ q^l*a : 𝓞 E) : E)) ≤ house (x : E)*q + q^l*(2*c.C*c.base^b) := by
    push_cast
    refine (house_add_le ..).trans (add_le_add
      ((house_mul_le ..).trans (mul_le_mul_of_nonneg_left
        ((house_nat k.val).le.trans (Nat.cast_le.mpr k.isLt.le)) (house_nonneg _)))
      ((house_mul_le ..).trans (mul_le_mul (show house ((q:E)^l) ≤ (q:ℝ)^l by simpa using (house_nat (q^l)).le) ha (house_nonneg _)
        (by positivity))))
  have eq : x*i.val+ q^l*v' = x*j.val+ q^l*u' := by
    by_contra ne
    refine (space.trans_le ((c.spacing (n:=n) ?_ (sub_ne_zero.mpr ne)).trans
        ((House.house_sub_le ..).trans (add_le_add (bound i v' vb) (bound j u' ub))))).not_ge
      (by linarith)
    rw [map_sub,eqmod,sub_self]
  have ef := congrArg (fun a : 𝓞 E => (a : E)) eq
  push_cast at ef
  by_contra ne
  have q0 : (q : E)^l ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
  refine neg (power_multiplier (l:=l) hq (d := i.val - (j.val : ℤ))
    (by omega) (by omega) ?_ ?_)
  · rw [mul_div_cancel₀ _ q0]
    exact x.property
  · push_cast
    have : ((i.val:E)-j.val)*(x/ q^l) = u'-v' := by
      rw [← mul_div_assoc, div_eq_iff q0]
      linear_combination ef
    rw [this]
    exact u'.property.sub v'.property

public theorem tariff_lower (c : Codec E K) (ha : a ≤ n) (hb : b ≤ n)
    {q l : ℕ} (hq : q.Prime) (hq' : (q : ℝ) ≤ c.base^a)
    (x : 𝓞 E) (neg : ¬ IsIntegral ℤ ((x : E) / q^l))
    (space : 2*(house (x : E)*q + q^l*(2*c.C*c.base^b)) < c.base^n)
    (z : Word K n) (hz : (q : Word K n)^l*z = c.red n x) :
    log q - log (c.carryBound 1) ≤ (word c ha).gain (word c hb) z := by
  obtain ⟨S,hS,cover⟩ := cover_patch c ha 1
  let T : Set (Word K n) := (word c hb).patch
  let M := ((z*·) '' ((word c ha).patch : Set _)) + T
  let f (e : Fin q × Word K n) := z * e.1.val + e.2
  have inj : Set.InjOn f (Set.univ ×ˢ T) := by
    rintro ⟨i,v⟩ ⟨-,hv⟩ ⟨j,u⟩ ⟨-,hu⟩ eq
    obtain rfl := apart c hb hq x neg space z hz hv hu eq
    exact Prod.ext rfl (add_left_cancel eq)
  have : NeZero q := ⟨hq.ne_zero⟩
  have bound : log q + logSize T ≤ log (c.carryBound 1) + logSize M := by
    have eq : logSize (Set.univ : Set (Fin q)) = log q := by simp [logSize_univ]
    rw [←eq, ← logSize_prod Set.univ_nonempty
      (show T.Nonempty from ⟨_, (word c hb).sec_mem_patch 0⟩), ← logSize_image inj]
    refine (logSize_mono ?_).trans ((logSize_add_le ((z*·) '' S) M).trans
      (add_le_add ((logSize_image_le ..).trans hS) le_rfl))
    rintro _ ⟨⟨i,v⟩,⟨-,hv⟩,rfl⟩
    have hs := cover i.val (by
      push_cast
      have e : house (i.val : E) = i.val := by simpa using house_intCast (K:=E) i.val
      rw [e, one_mul]
      exact le_trans (Nat.cast_le.mpr i.isLt.le) hq')
    rw [map_natCast] at hs
    obtain ⟨s,hs,w,hw,eq⟩ := hs
    change s+w = _ at eq
    refine ⟨_,⟨s,hs,rfl⟩,_,⟨_,⟨w,hw,rfl⟩,v,hv,rfl⟩,?_⟩
    change z*s+(z*w+v) = z*i.val+v
    rw [← add_assoc, ← mul_add,eq]
  rw [gain_eq]
  change _ ≤ logSize M - logSize T
  linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
