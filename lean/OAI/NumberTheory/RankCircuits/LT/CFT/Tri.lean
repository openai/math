module

import Mathlib.Data.Nat.Prime.Factorial
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Gen
public import Mathlib.NumberTheory.LSeries.PrimesInAP

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

namespace Three

private def rock (p : Nat.Primes) : ℚˣ := Units.mk0 p.val (by exact_mod_cast p.prop.ne_zero)
abbrev dot (p) := (default : Spot ℚ (some p))

private lemma pair : ∃ q : Nat.Primes → Nat.Primes, Tendsto q cofinite cofinite ∧
    ∀ m : ℕ, 0 < m → ∀ᶠ p in cofinite, m ∣ (q p).val + p.val := by
  have aux (p : Nat.Primes) :
      ∃ q : Nat.Primes, p.val < q.val ∧ (p.val - 1).factorial ∣ q.val + p.val := by
    have cop : p.val.Coprime (p.val-1).factorial := by
      rw [p.prop.coprime_iff_not_dvd, p.prop.dvd_factorial]
      have := p.prop.pos
      omega
    obtain ⟨q, gt, pq, e⟩ := Nat.forall_exists_prime_gt_and_zmodEq p.val
      (a:= -(p.val : ℤ)) (Nat.factorial_ne_zero (p.val-1)) (by apply IsCoprime.neg_left; simpa using cop)
    refine ⟨⟨q,pq⟩, gt, ?_⟩
    rw [← Int.natCast_dvd_natCast]
    simpa using Int.modEq_iff_dvd.mp e.symm
  choose q g d using aux
  refine ⟨q, ?_, fun m hm => (cofinite_large m).mono fun p hp =>
    (Nat.dvd_factorial hm (by omega)).trans (d p)⟩
  intro s hs
  have f : sᶜ.Finite := hs
  refine ((eventually_all_finite f).mpr (fun r _ => cofinite_large r.val)).mono ?_
  exact fun p hp => of_not_not (fun e => (g p).not_gt (hp (q p) e))

private lemma bill_p (p : Nat.Primes) :
    bill (Ade.diagU (rock p)) = bill (dot p).P := by
  refine div_ext fun s v => v.prime.digit_anti.injective ?_
  rw [←bill_digit,←bill_digit]
  change ‖v.place.read (Ade.diag (p.val:ℚ))‖ =
    ‖v.place.read ((dot p).place.post (dot p).pi.val)‖
  rw [Place.read_diag,map_natCast]
  by_cases e : s=p
  · subst s; obtain rfl : v = dot p := Subsingleton.elim ..
    rw [Place.read_post,Spot.coe_pi]
  · have ne : v.place ≠ (dot p).place := fun h => e (by simpa using congrArg Place.row h)
    rw [Place.read_post_of_ne ne,norm_one, ← map_natCast (algebraMap ℚ_[s] v.F), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes s.prop p.prop).mpr (Subtype.val_injective.ne e))

private def ratio (q p : Nat.Primes) : ℚˣ := (-1) * rock q / rock p

private def sweep (a : ℚˣ) : Ide ℚ :=
  Ade.diagU a / Ade.postU none (B.diagU none a)

private lemma bill_ratio (q p : Nat.Primes) :
    bill (sweep (ratio q p)) = bill ((dot q).P / (dot p).P) := by
  have neg : bill (Ade.diagU (-1:ℚˣ)) = 0 :=
    div_ext fun s v => (bill_zero ..).mpr (by
      change ‖v.place.read (Ade.diag (-1))‖ = 1
      simp)
  rw [sweep,bill_div,bill_arch,sub_zero,ratio,map_div,map_mul,bill_div,bill_mul,
    neg,zero_add,bill_p,bill_p,bill_div]

private lemma ratio_limit (s : Nat.Primes) (q : Nat.Primes → Nat.Primes)
    (h : ∀ m : ℕ, 0 < m → ∀ᶠ p in cofinite, m ∣ (q p).val + p.val) :
    Tendsto (fun p => ((ratio (q p) p).val : ℚ_[s])) cofinite (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hs : ‖(s.val:ℚ_[s])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr dvd_rfl
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he hs
  filter_upwards [h (s.val ^ n) (pow_pos s.prop.pos n), eventually_cofinite_ne s] with p hp ne
  have norm : ‖(p.val : ℚ_[s])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes s.prop p.prop).mpr
      (Subtype.val_injective.ne (Ne.symm ne)))
  have nz : (p.val : ℚ_[s]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  obtain ⟨k,e⟩ := hp
  rw [dist_eq_norm, ratio, Units.val_div_eq_div_val, Units.val_mul]
  change ‖↑((-1) * ((q p).val:ℚ) / (p.val:ℚ)) - (1:ℚ_[s])‖ < _
  push_cast
  rw [div_sub_one nz,neg_one_mul, ← neg_add', norm_div, norm, div_one, norm_neg,
    ← Nat.cast_add,e,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt hn

private lemma sweep_tip (S : Parcel) (q : Nat.Primes → Nat.Primes)
    (h : ∀ m : ℕ, 0 < m → ∀ᶠ p in cofinite, m ∣ (q p).val + p.val) :
    Tendsto (fun p => sweep (ratio (q p) p)) cofinite (head S) := by
  rw [tendsto_head]
  rintro (_|s) _
  · have eq (a) : Ade.getU none (sweep a) = 1 := by
      rw [sweep,map_div,div_eq_one]
      refine Units.ext ?_
      change Ade.diag a.val none = Ade.post none _ none
      rw [Ade.post_apply, Ade.diag_apply]
      rfl
    simp [eq]
  · have eq (a) : (Ade.getU (some s) (sweep a)).val =
        algebraMap ℚ_[s] _ (a.val : ℚ_[s]) := by
      rw [sweep,map_div]
      rw [show Ade.getU (some s) (Ade.postU none _) = 1 from
        Units.ext (Ade.post_apply_of_ne (by simp) _), div_one]
      change Ade.diag a.val (some s) = _
      exact DFunLike.congr_fun (Subsingleton.elim ((Ade.get (some s)).comp (Ade.diag (K:=ℚ)))
        ((algebraMap ℚ_[s] _).comp (Rat.castHom _))) a.val
    rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
    simpa only [Function.comp_def,eq,map_one,Units.val_one] using
      ((continuous_algebraMap ℚ_[s] (B ℚ (some s))).tendsto 1).comp (ratio_limit s q h)

variable (θ : Ide ℚ →* ℂ)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (quad : ∀ x, θ x ^ 2 = 1)

include quad prin

private lemma sweep_eq (q p : Nat.Primes) :
    θ (sweep (ratio q p)) = θ (Ade.postU none (-1)) := by
  have ev (p : Nat.Primes) : θ (Ade.postU none (B.diagU none (rock p))) = 1 := by
    have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    let y := Units.map (algebraMap ℝ (B ℚ none)).toMonoidHom
      (Units.mk0 (Real.sqrt p.val) (by positivity))
    have e : y ^ 2 = B.diagU none (rock p) := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      change algebraMap ℝ _ (Real.sqrt p.val) ^ 2 = B.diag none (p.val:ℚ)
      rw [← map_pow, Real.sq_sqrt pos.le, map_natCast, map_natCast]
    rw [← e,map_pow,map_pow,quad]
  have ediv (x y) : θ (x / y) = θ x * θ y := by
    rw [← mul_one (θ (x/y)), ← quad y,sq,← mul_assoc, ← map_mul,div_mul_cancel]
  rw [sweep,ediv,prin,one_mul,ratio,map_div,map_div,ediv,
    map_mul,map_mul,map_mul,ev,ev,mul_one,mul_one]
  congr 2
  refine Units.ext ?_
  change B.diag none (-1:ℚ) = -1; simp

lemma compute (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (kills : ∀ᶠ p : Nat.Primes in cofinite, p.val % 3 = 1 → θ (dot p).P = 1) :
    ∀ᶠ p : Nat.Primes in cofinite, p.val % 3 ≠ 1 →
      θ (dot p).P = θ (Ade.postU none (-1)) := by
  obtain ⟨q,t,m⟩ := pair
  obtain ⟨S,h⟩ := (gale nh).exists
  have fresh : ∀ᶠ p in cofinite, p ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [cofinite_large 3, m 3 (by decide), t.eventually kills, fresh,
    t.eventually fresh, (sweep_tip S q m).eventually (tip_adj h)]
    with p lp d eq up uq k np
  have mod : (q p).val % 3 = 1 := by
    have : ¬ 3 ∣ p.val :=
      (Nat.prime_three.coprime_iff_not_dvd).mp
        ((Nat.coprime_primes Nat.prime_three p.prop).mpr lp.ne)
    omega
  let y := (dot (q p)).P / (dot p).P
  have k1 : θ (sweep (ratio (q p) p)) = θ y := by
    rw [← div_mul_cancel (sweep _) y,map_mul]
    rw [k y (by simp [y,trunk_P up,trunk_P uq]) (by
      rw [bill_div,bill_ratio]; exact sub_self _),one_mul]
  rw [← sweep_eq θ prin quad (q p) p,k1]
  rw [← mul_one (θ y), ← quad (dot p).P, sq, ← mul_assoc, ← map_mul]
  unfold y
  rw [div_mul_cancel, eq mod, one_mul]

end Three

open Three

lemma tri [Gust] {L : Type} [Field L] [NumberField L]
    (t : Flight ℚ L) (d : t.d = 2)
    (hs : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      t.Split v ↔ p.val % 3 = 1)
    (θ : (Ade ℚ)ˣ →* ℂ) (cont : Continuous θ)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (norm : ∀ y, θ (t.NAU y) = 1)
    (nontriv : ∃ x, θ x ≠ 1) :
    θ (Ade.postU none (-1)) = -1 ∧
    ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      θ v.P = if t.Split v then 1 else -1 := by
  have quad (x) : θ x ^ 2 = 1 := by
    have e : t.NAU (Ade.mapU t.i x) = x ^ t.d := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      exact t.NA_i x.val
    rw [← d, ← map_pow, ← e, norm]
  have kills {p} (v : Spot ℚ (some p)) (h : t.Split v) : θ v.P = 1 := by
    obtain ⟨w,u⟩ := Spot.under_surjective t.i v
    simpa [t.NAU_P u,Flight.stretch,h] using norm w.P
  have nh := cold θ cont (by
    refine (Set.toFinite ({1,-1}:Set ℂ)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact sq_eq_one_iff.mp (quad x))
  have m := compute θ prin quad nh (hs.mono fun p s h => kills _ ((s _).mpr h))
  have f : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      θ v.P = if t.Split v then 1 else θ (Ade.postU none (-1)) := by
    filter_upwards [hs,m] with p s h v
    obtain rfl : v = dot p := Subsingleton.elim ..
    split
    · exact kills _ ‹_›
    · exact h (mt (s _).mpr ‹_›)
  rcases sq_eq_one_iff.mp (quad (Ade.postU none (-1))) with e|e
  · obtain ⟨x,ne⟩ := nontriv
    simp only [e, ite_self] at f
    exact (ne (stop θ nh prin f x)).elim
  · rw [e] at f
    exact ⟨e,f⟩
