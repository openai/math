module

public import OAI.NumberTheory.RankCircuits.Place.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
section

lemma cp_p_lt (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl

abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs

lemma FinPlace.nontriv (v : FinPlace K) : v.av.IsNontrivial := by
  have h : v.av v.1.val < 1 := by simpa [av] using cp_p_lt v.1
  exact ⟨_, fun hz => by
    have hz' := congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz', h.ne⟩

lemma FinPlace.prime_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.1 = w.1 := by
  have h : w.av v.1.val < 1 := h.lt_one_iff.mp (by simp [av, cp_p_lt])
  rw [av, Place.fin_abs, map_natCast, cp_norm_nat_lt] at h
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)


lemma FinPlace.av_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.av = w.av := by
  have h' := prime_eq h
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e := congrFun hc (v.1.val : K)
  simp only [av, Place.fin_abs, map_natCast] at e
  rw [h'] at e
  have hp : 0 < ‖(w.1.val : Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have : c = 1 := by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp, e, one_mul]
  subst c
  ext x; simpa using congrFun hc x

lemma weak_basic (s : Finset (FinPlace K)) (b : s → K)
    (hb : ∀ v w : s, v.val.av = w.val.av → b v = b w)
    (r : s → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, ∀ v, v.val.av (x - b v) < r v := by
  let f (v : s) := v.val.av
  let g := fun v => Set.rangeFactorization f v
  let S := Set.range f
  let X := (u : S) → WithAbs u.val
  let U : Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hx : U.Nonempty := by
    choose j hj using hg
    refine ⟨fun u => WithAbs.toAbs _ (b (j u)), Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))), dist_self]
    exact hr _
  have hd : DenseRange (algebraMap K X) := AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_,v,rfl⟩; exact FinPlace.nontriv _)
    (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he; exact hn (Subtype.ext (FinPlace.av_eq he)))
  obtain ⟨x,hx⟩ := hd.exists_mem_open ho hx
  refine ⟨x, fun v => ?_⟩
  have h := Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq, dist_eq_norm_sub] at h
  exact h

end

lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _

lemma cp_norm_int_lt (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z := by
  rw [lt_iff_le_and_ne, eq_true (cp_norm_int_le_one _ _), true_and, ne_eq, cp_norm_int_unit, not_not]

def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val

lemma finRad_ne (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p,h,dvd_rfl⟩

omit [NumberField K] in
lemma FinPlace.int_le (v : FinPlace K) (z : ℤ) : v.av z ≤ 1 := by simp [av, cp_norm_int_le_one]

omit [NumberField K] in
lemma FinPlace.ultra (v : FinPlace K) (x y : K) : v.av (x + y) ≤ max (v.av x) (v.av y) := by
  simp only [av, Place.fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

open Topology

lemma exists_rad_pow (s : Finset Nat.Primes) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) (x : K) :
    ∃ n : ℕ, ∀ v : FinPlace K, v.1 ∈ s → v.av (↑(finRad s ^ n : ℤ) * x) < r v := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ finPlaces K s, v.av (↑(finRad s ^ n : ℤ) * x) < r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  have h : v.av (finRad s) < 1 := by
    rw [FinPlace.av, Place.fin_abs, map_intCast, cp_norm_int_lt, p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.av.nonneg _) h).mul_const (v.av x)
  rw [zero_mul] at t
  simpa only [map_mul, Int.cast_pow, map_pow] using t.eventually_lt_const (hr v)

lemma out_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ s : Finset α, ∀ a, a ∉ s → P a := by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset, by simp⟩

lemma cofinite_av_le (x : K) : ∀ᶠ v : FinPlace K in cofinite, v.av x ≤ 1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)

/-- Clear denominators outside s with arbitrary precision on s. -/
lemma clear_outside (s : Finset Nat.Primes) (x : K) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ z : ℤ, (∀ p ∈ s, ‖(z : Cp p)‖ = 1) ∧
      (∀ v : FinPlace K, v.1 ∈ s → v.av (z * x - x) < r v) ∧
      (∀ v : FinPlace K, v.1 ∉ s → v.av (z * x) ≤ 1) := by
  classical
  obtain ⟨S,hS⟩ := out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t := S \ s
  obtain ⟨n, hn⟩ := exists_rad_pow s r hr x
  obtain ⟨m, hm⟩ := exists_rad_pow t (fun _ => 1) (by simp) x
  have h : IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
  obtain ⟨a,b,e⟩ : IsCoprime (finRad s^(n+1)) (finRad t^m) := h.pow
  refine ⟨b * finRad t^m, ?_, ?_, ?_⟩
  · intro p hp
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz : b * finRad t ^ m = 1 + (-a * finRad s) * finRad s^n := by linear_combination e
    rw [hz, Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left,
      Int.cast_mul, mul_assoc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)) (hn v hv)
  · intro v hv
    by_cases h : v.1 ∈ S
    · rw [Int.cast_mul, mul_assoc, map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
    · rw [map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hS _ h _)

lemma clear_p (x : K) (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) :
    ∃ z : ℤ, ‖(z : Cp p)‖ = 1 ∧ IsIntegral ℤ (z * x) := by
  obtain ⟨z,hz,_,hh⟩ := clear_outside {p} x (fun _ => 1) (by simp)
  have hu := hz p (by simp)
  refine ⟨z,hu,integral_of_fin fun q w => ?_⟩
  by_cases h : q = p
  · subst q; simpa [norm_mul, hu] using hx w
  · exact hh ⟨q,w⟩ (by simpa)


lemma weak_finite (s : Finset Nat.Primes) (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.1 ∈ s → w.1 ∈ s → v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, (∀ v : FinPlace K, v.1 ∈ s → v.av (x - b v) < r v) ∧
      ∀ v : FinPlace K, v.1 ∉ s → v.av x ≤ 1 := by
  obtain ⟨x,hx⟩ := weak_basic (finPlaces K s) (fun v => b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v => r v)
    (fun _ => hr _)
  obtain ⟨z,_,h,hh⟩ := clear_outside s x r hr
  refine ⟨z * x, fun v hv => ?_, hh⟩
  rw [← sub_add_sub_cancel (z * x) x]
  exact lt_of_le_of_lt (v.ultra ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))

lemma weak_fin (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hc : ∀ᶠ v in cofinite, b v = 0 ∧ r v = 1) :
    ∃ x, ∀ v, v.av (x - b v) ≤ r v := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x,h,h'⟩ := weak_finite s b (fun v w _ _ => hb v w) r hr
  refine ⟨x, fun v => ?_⟩
  by_cases hv : v.1 ∈ s
  · exact (h v hv).le
  · have hv' : b v = 0 ∧ r v = 1 := hs _ hv _
    simpa [hv'.1,hv'.2] using h' v hv

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := FinPlace.av ⟨p,v⟩

lemma weak_int (b : FinEmb K p → K) (hb : ∀ v w, padAV v = padAV w → b v = b w)
    (h : ∀ v : FinEmb K p, ‖v (b v)‖ ≤ 1) (r : FinEmb K p → ℝ) (hr : ∀ v : FinEmb K p, 0 < r v) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x - v (b v)‖ < r v := by
  classical
  let t (v : FinPlace K) := if hv : v.1 = p then b (hv ▸ v.2) else 0
  let s (v : FinPlace K) := if hv : v.1 = p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x,hx,hx'⟩ := weak_finite {p} t (by
    rintro ⟨q,v⟩ ⟨u,w⟩ hq hu he
    simp at hq hu
    subst q u
    simpa [t] using hb v w he) s (by intro v; unfold s; split <;> simp [hr])
  have hv (v : FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1 := by
    simpa [FinPlace.av,t,s] using hx ⟨p,v⟩ (by simp)
  refine ⟨⟨x,integral_of_fin fun q w => ?_⟩, fun v => (hv v).1⟩
  by_cases hq : q = p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_,w⟩ (by simpa)

lemma weak_single (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ y : 𝓞 K, (∀ w : FinEmb K p, padAV w = padAV v → ‖w y - w x‖ < r w) ∧
      ∀ w : FinEmb K p, padAV w ≠ padAV v → ‖w y‖ < r w := by
  classical
  obtain ⟨y,hy⟩ := weak_int (fun w => if padAV w = padAV v then x else 0)
    (by intros _ _ h; rw [h]) (by
      intro w; split
      · rename_i h
        change padAV w x ≤ 1; rw [h]; exact hx
      · simp) r hr
  exact ⟨y, (by intros w h; simpa [h] using hy w), by intros w h; simpa [h] using hy w⟩

end OAI.NumberTheory.RankCircuits
