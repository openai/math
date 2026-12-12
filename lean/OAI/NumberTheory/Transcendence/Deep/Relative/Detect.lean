module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Aura
public import OAI.NumberTheory.Transcendence.Deep.Relative.VGood
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.Transcendence.Deep.Primitive.UltraPair
import OAI.NumberTheory.Transcendence.Deep.RZ.Amalgamate

/-!
# Detection by Teichmüller values

A luminous value on the belt at Gauss is determined by values at ordinary
Teichmüller points with their Teichmüller root sequences, all paths.

To prove this at precision n we descend from Gauss to an algebraic closure
of ℚ(variable), using the variable as nth root. Its valuation patch admits
Teichmüller specializations (variable also goes to Teichmüller), by embedding
into an ultrapower with the variable sent to a sequence of Teichmüller points.
Nonvanishing persists over sufficiently small patches, so we conclude by
specializing there.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel

open MumfordTate.M MeasureET Arith.Local Filter

@[expose] public section

namespace UnramRoot
variable {p : ℕ}

lemma map {M N : Type*} [Monoid M] [Monoid N]
    {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    {x : M} (hx : UnramRoot p x) (f : F) : UnramRoot p (f x) :=
  let ⟨n, h, hp, he⟩ := hx
  ⟨n, h, hp, by rw [← map_pow, he, map_one]⟩

lemma norm {K : Type*} [NormedField K] {x : K} (hx : UnramRoot p x) : ‖x‖ = 1 := by
  obtain ⟨n, h, _, he⟩ := hx
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) h, ← norm_pow, he, norm_one]

lemma value {R : Type*} [CommRing R] {s : RootSeq p R} (hs : UnramRoot p s)
    (i : ℕ) : UnramRoot p (s.z i) :=
  let ⟨n, h, hp, he⟩ := hs
  ⟨n, h, hp, congrArg (fun t : RootSeq p R => t.z i) he⟩

lemma pow {M : Type*} [Monoid M] {x : M} (hx : UnramRoot p x)
    (m : ℕ) : UnramRoot p (x^m) :=
  let ⟨n, h, hp, he⟩ := hx
  ⟨n, h, hp, by rw [pow_right_comm, he, one_pow]⟩

lemma exists_seq {R : Type*} [CommRing R] {x : R} (hx : UnramRoot p x) :
    ∃ s : RootSeq p R, s.z 0 = x ∧ UnramRoot p s := by
  obtain ⟨n, h, hp, he⟩ := hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x ^ (p*k) = x := by
    rcases (Nat.one_le_iff_ne_zero.mpr h).eq_or_lt with rfl|hn
    · rw [pow_one] at he
      exact ⟨0, by simp [he]⟩
    obtain ⟨k, _, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hp hn
    exact ⟨k, by rw [← Nat.mod_add_div (p*k) n, pow_add, pow_mul _ n, he,
      one_pow, mul_one, hk, pow_one]⟩
  refine ⟨⟨fun i => x^(k^i), fun i => ?_⟩, by simp, n, h, hp, RootSeq.ext fun i => ?_⟩
  · rw [← pow_mul', pow_succ', ← mul_assoc, pow_mul, hk]
  · change (x^_)^_ = 1
    rw [pow_right_comm, he, one_pow]

lemma exists_xs {R : Type*} [CommRing R] {a x : R}
    (hx : UnramRoot p x) {n : ℕ} (e : x^(p^n) = a) :
    ∃ xs : RootsOf p a, xs.z n = x ∧ UnramRoot p xs.seq := by
  obtain ⟨s, hs, h⟩ := hx.exists_seq
  exact ⟨⟨s^(p^n), by rw [RootSeq.pow_z, hs, e]⟩, (s.z_pow n).trans hs, h.pow _⟩

end UnramRoot

structure ClosedPt (S : Stage) (p : ℕ) [Fact p.Prime] where
  x : Qpbar p
  hx : S.On x
  xs : RootsOf p x
  teich : UnramRoot p xs.seq

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I]
    {K : TraceKit S.base.line S.a} {p : ℕ} [Fact p.Prime] (T : BaseTransport S I K)

namespace ClosedPt
variable (q : ClosedPt S p)

lemma unram : UnramRoot p q.x := q.xs.init ▸ q.teich.value 0

abbrev pt := closedPt q.x q.hx
abbrev planet (g : K.Arrow q.pt) : Planet S K p :=
  ⟨q.pt, ⟨integers _⟩, g, q.xs⟩

lemma mem (g : K.Arrow q.pt) : q.planet g ∈ belt :=
  ⟨q.unram.norm.le, (show ‖q.x⁻¹‖ ≤ 1 by rw [norm_inv, q.unram.norm, inv_one])⟩

end ClosedPt

variable {T} in
def Aura.closed {l : ℕ} (q : ClosedPt S p) (g : K.Arrow q.pt) :
    Belt p T l →ₐ[ℚ_[p]] BT p (integers (Qpbar p)) l :=
  Aura.ev (q.mem g)

end

namespace Detection

open Polynomial Function UltraPair

/-! ### A sequence of Teichmüller units realizing the Gauss norm -/

variable {p : ℕ} [hp : Fact p.Prime]

lemma sequence :
    ∃ x : ℕ → Qpbar p, (∀ i, UnramRoot p (x i)) ∧
      ∀ ⦃i j⦄, i ≠ j → 1 ≤ ‖x i - x j‖ := by
  choose x hx using fun i => HasEnoughRootsOfUnity.exists_primitiveRoot (Qpbar p) (p*i+1)
  have hc (i) : p.Coprime (p*i+1) := by simp
  refine ⟨x, fun i => ⟨_, Nat.succ_ne_zero _, hc i, (hx i).pow_eq_one⟩,
    fun i j h => le_of_not_gt fun he => h ?_⟩
  have e := eq_of_pow_eq_one (hp.1.coprime_iff_not_dvd.mp ((hc i).mul_right (hc j)))
    (by rw [pow_mul, (hx i).pow_eq_one, one_pow])
    (by rw [pow_mul', (hx j).pow_eq_one, one_pow]) he
  apply mul_left_cancel₀ (NeZero.ne p)
  apply Nat.succ.inj
  change p*i+1 = p*j+1
  rw [(hx i).eq_orderOf, (hx j).eq_orderOf, e]

section

open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (x : ℕ → K)
  (hx : ∀ i, ‖x i‖ = 1) (hd : ∀ ⦃i j⦄, i ≠ j → 1 ≤ ‖x i - x j‖)

lemma ultra_sub {a b : K} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) :
    ‖a-b‖ < c := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max ..).trans_lt (max_lt ha (by rwa [norm_neg]))

include hx hd

lemma coeff_lt (f : K[X]) {c : ℝ}
    (h : ∃ᶠ i in cofinite, ‖f.eval (x i)‖ < c) :
    ∀ n, ‖f.coeff n‖ < c := by
  induction hf : f.natDegree generalizing f with
  | zero =>
    obtain ⟨i, hi⟩ := h.exists
    rw [eq_C_of_natDegree_eq_zero hf, eval_C] at hi
    rintro (_|n)
    · exact hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact (norm_nonneg _).trans_lt hi
  | succ m ih =>
    obtain ⟨i, hi⟩ := h.exists
    let g := f /ₘ (X - C (x i))
    have he : C (f.eval (x i)) + g * (X - C (x i)) = f := by
      rw [← modByMonic_X_sub_C_eq_C_eval, mul_comm, modByMonic_add_div]
    have hg : ∀ n, ‖g.coeff n‖ < c := by
      refine ih g ?_ (by simp [g, natDegree_divByMonic _ (monic_X_sub_C _), hf])
      refine (h.and_eventually (eventually_cofinite_ne i)).mono ?_
      rintro j ⟨hj, ne⟩
      rw [← he, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at hj
      have h' := ultra_sub hj hi
      rw [add_sub_cancel_left, norm_mul] at h'
      exact (le_mul_of_one_le_right (norm_nonneg _) (hd ne)).trans_lt h'
    intro n
    rw [← he, coeff_add]
    apply (norm_add_le_max ..).trans_lt
    refine max_lt ?_ ?_
    · rw [coeff_C]; split
      · exact hi
      · rw [norm_zero]; exact (norm_nonneg _).trans_lt hi
    · rw [mul_sub, coeff_sub, coeff_mul_C]
      apply ultra_sub
      · cases n
        · simpa using ((norm_nonneg _).trans_lt hi)
        · rw [coeff_mul_X]; apply hg
      · rw [norm_mul, hx, mul_one]; apply hg

lemma realize {k : Type*} [Field k] (ι : k →+* K)
    (v : AbsoluteValue k ℝ) (hv : ∀ a, ‖ι a‖ = v a) (f : k[X]) :
    ∀ᶠ i in cofinite, ‖f.eval₂ ι (x i)‖ = f.gaussNorm v 1 := by
  have hlo : ∀ᶠ i in cofinite, f.gaussNorm v 1 ≤ ‖f.eval₂ ι (x i)‖ := by
    by_contra! h
    obtain ⟨n, hn⟩ := f.exists_eq_gaussNorm v 1
    have e := coeff_lt x hx hd (f.map ι) (by simpa only [eval_map] using h) n
    rw [coeff_map, hv, hn, one_pow, mul_one] at e
    exact lt_irrefl _ e
  filter_upwards [hlo] with i hi
  refine le_antisymm (Gauss.norm_eval_le (hx i).le f fun n => ?_) hi
  rw [hv]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl n

end

abbrev F := Ultrafilter.of (cofinite : Filter ℕ)
abbrev Power (p : ℕ) [Fact p.Prime] := FieldProduct F (fun _ => Qpbar p)
abbrev vals (p : ℕ) [Fact p.Prime] (_ : ℕ) := integers (Qpbar p)

open Rat.AbsoluteValue

lemma rat_norm {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] (a : ℚ) :
    ‖algebraMap ℚ K a‖ = padic p a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p], norm_algebraMap', PX.padic_apply, eq_ratCast]

lemma embed_rat {x : ℕ → Qpbar p} (hx : ∀ i, ‖x i‖ = 1)
    (hd : ∀ ⦃i j⦄, i ≠ j → 1 ≤ ‖x i - x j‖) (E : Power p)
    {y : PX.C p} (hy : IsGauss (algebraMap ℚ _) y) :
    ∃ j : RatFunc ℚ →+* E.L, j RatFunc.X = E.map x ∧
      (E.valuation (vals p)).comap j = (integers _).comap hy.evalRat := by
  let u : ℚ[X] →+* (ℕ → Qpbar p) := RingHom.pi fun i => (aeval (x i)).toRingHom
  let t := algebraMap ℚ[X] (RatFunc ℚ)
  have norm_u (f) : ∀ᶠ i in F, ‖u f i‖ = ‖hy.evalRat (t f)‖ := by
    rw [hy.evalRat_polynomial, hy.norm_eval _ (padic p) rat_norm]
    exact Ultrafilter.of_le _ (realize x hx hd _ (padic p) rat_norm f)
  have hinj : Injective (E.map.comp u) := by
    rw [injective_iff_map_eq_zero]
    intro f h
    rw [RingHom.comp_apply, ← map_zero E.map, E.eq] at h
    obtain ⟨i, hi, he⟩ := (h.and (norm_u f)).exists
    rw [hi, Pi.zero_apply, norm_zero, eq_comm, norm_eq_zero, map_eq_zero] at he
    exact (map_eq_zero_iff t (IsFractionRing.injective ..)).mp he
  let j : RatFunc ℚ →+* E.L := IsFractionRing.lift hinj
  have lift f : j (t f) = E.map (u f) := IsFractionRing.lift_algebraMap hinj _
  refine ⟨j, ?_, ?_⟩
  · rw [← RatFunc.algebraMap_X, lift, show u X = x from funext fun i => aeval_X _]
  ext r
  obtain ⟨z, hz⟩ := E.surj (j r)
  have eq : r * t r.denom = t r.num :=
    ((div_eq_iff ((map_ne_zero_iff t (IsFractionRing.injective ..)).mpr r.denom_ne_zero)).mp
      r.num_div_denom).symm
  have mul : E.map (z * u r.denom) = E.map (u r.num) := by
    rw [map_mul, hz, ← lift, ← lift, ← map_mul, eq]
  have norm_z : ∀ᶠ i in F, ‖z i‖ = ‖hy.evalRat r‖ := by
    filter_upwards [(E.eq ..).mp mul, norm_u r.num, norm_u r.denom] with i hi hn hd
    rw [← hi, Pi.mul_apply, norm_mul, hd] at hn
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr ((map_ne_zero hy.evalRat).mpr
      ((map_ne_zero_iff t (IsFractionRing.injective ..)).mpr r.denom_ne_zero)))
    rw [hn, ← norm_mul, ← map_mul, eq]
  rw [ValuationSubring.mem_comap, ← hz]
  exact (E.mem_range _ _).trans ((eventually_congr (norm_z.mono fun _ h =>
    (show _ ≤ (1:ℝ) ↔ _ ≤ (1:ℝ) from iff_of_eq (congrArg (· ≤ (1:ℝ)) h)))).trans eventually_const)

/-! ### Specialize a patch -/

section extend

variable {R S K : Type*} [CommRing R] [CommRing S]
    [Field K] [IsAlgClosed K]

lemma extend_alg [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Injective (algebraMap R S)) (f : R →+* K) :
    ∃ g : S →+* K, g.comp (algebraMap R S) = f := by
  have := RingHom.ker_isPrime f
  obtain ⟨q, _, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker f) (⊥ : Ideal S) (by
      change Ideal.comap (algebraMap R S) ⊥ ≤ _
      rw [Ideal.comap_bot_of_injective _ hi]
      exact bot_le)
  have : q.LiesOver (RingHom.ker f) := ⟨e.symm⟩
  let := f.kerLift.toAlgebra
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (show Injective (algebraMap (R ⧸ RingHom.ker f) K) from f.kerLift_injective)
  let g : S ⧸ q →ₐ[R ⧸ RingHom.ker f] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun r =>
    g.commutes (Ideal.Quotient.mk _ r)⟩

lemma extend (i : R →+* S) (hi : Injective i) (h : i.IsIntegral)
    {V : ValuationSubring K} (f : R →+* V) :
    ∃ g : S →+* V, g.comp i = f := by
  let := i.toAlgebra
  have : Algebra.IsIntegral R S := ⟨h⟩
  obtain ⟨g, e⟩ := extend_alg hi (V.subtype.comp f)
  refine ⟨g.codRestrict _ ?_, RingHom.ext fun r => Subtype.ext (DFunLike.congr_fun e r)⟩
  intro x
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (IsIntegral.map_of_comp_eq f g e.symm (Algebra.IsIntegral.isIntegral x))
  rw [← hy]; exact y.property

end extend

lemma finite_spread {R V L : Type*} [CommRing R] [CommRing V] [CommRing L]
    (π : (ℕ → V) →+* L) (hs : Surjective π)
    (he : ∀ x y, π x = π y → ∀ᶠ i in F, x i = y i)
    (ht : Algebra.FiniteType ℤ R) (f : R →+* L)
    (a : R) (x : ℕ → V) (hx : f a = π x) :
    ∀ᶠ i in F, ∃ g : R →+* V, g a = x i := by
  obtain ⟨σ, _, u, hu⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp ht
  choose z hz using fun j => hs (f (u (MvPolynomial.X j)))
  let h : MvPolynomial σ ℤ →+* (ℕ → V) := (MvPolynomial.aeval z).toRingHom
  have e : π.comp h = f.comp u.toRingHom :=
    MvPolynomial.ringHom_ext
      (DFunLike.congr_fun (Subsingleton.elim
        ((π.comp h).comp MvPolynomial.C) ((f.comp u.toRingHom).comp MvPolynomial.C)))
      (by intro j; change π (MvPolynomial.aeval _ _) = _; rw [MvPolynomial.aeval_X]; exact hz _)
  have die y (hy : y ∈ RingHom.ker u.toRingHom) : ∀ᶠ i in F, h y i = 0 :=
    he (h y) 0 (by
      rw [← RingHom.comp_apply, e, RingHom.comp_apply, RingHom.mem_ker.mp hy, map_zero, map_zero])
  obtain ⟨s, gen⟩ := IsNoetherian.noetherian (RingHom.ker u.toRingHom)
  obtain ⟨b, rfl⟩ := hu a
  filter_upwards [(eventually_all_finset s).mpr
    (fun y hy => die y (by rw [← gen]; exact Submodule.subset_span hy)),
    he (h b) x ((DFunLike.congr_fun e b).trans hx)] with i hi hi'
  let k := (Pi.evalRingHom _ i).comp h
  have hk : RingHom.ker u.toRingHom ≤ RingHom.ker k := by
    rw [← gen, Submodule.span_le]
    exact fun y hy => hi y hy
  exact ⟨u.toRingHom.liftOfSurjective hu ⟨k, hk⟩,
    (RingHom.liftOfSurjective_comp_apply ..).trans hi'⟩

lemma patch_spec {K : Type*} [Field K] {v : RZ K} (U : Patch v)
    {a : K} (ha : a ∈ U.s)
    {x : ℕ → Qpbar p} (hx : ∀ i, UnramRoot p (x i)) (E : Power p)
    (u : K →+* E.L) (hv : v.ring ≤ (E.valuation (vals p)).comap u)
    (he : u a = E.map x) :
    ∃ g : U.R →+* integers (Qpbar p),
      UnramRoot p ((g ⟨a, Patch.mem_R ha⟩ : Qpbar p)) := by
  let R := Subring.closure U.s
  have hle : R ≤ U.R := Subring.closure_le.mpr (fun _ => Patch.mem_R)
  have ht : Algebra.FiniteType ℤ R :=
    (subalgebraOfSubring R).fg_iff_finiteType.mp
      ⟨U.finite.toFinset, by rw [Set.Finite.coe_toFinset, Algebra.adjoin_int]⟩
  let j := Subring.inclusion hle
  have hj : j.IsIntegral := by
    let := j.toAlgebra
    let k : U.R →ₐ[R] K := { U.R.subtype with commutes' := fun _ => rfl }
    intro z
    exact (isIntegral_algHom_iff k Subtype.val_injective).mp (RZ.mem_regular_over.mp z.property)
  let f := (RZ.valuationMap u hv).comp (U.final.comp j)
  let a' : R := ⟨a, Subring.subset_closure ha⟩
  obtain ⟨i, g₀, hg⟩ := (finite_spread (V := integers (Qpbar p))
    (E.valMap (vals p)) (E.surj_valMap _) (fun _ _ => (E.eq_valMap ..).mp)
    ht f a' (fun i => ⟨x i, (hx i).norm.le⟩) (Subtype.ext he)).exists
  obtain ⟨g, h⟩ := extend j (Subring.inclusion_injective _) hj g₀
  use g
  change UnramRoot p ((g.comp j) a' : Qpbar p)
  rw [h, hg]
  exact hx i

/-- Availability of Teichmüller specializations. -/
def Rich (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (v : RZ K) (a : K) : Prop :=
  ∀ (U : Patch v) (ha : a ∈ U.s),
    ∃ g : U.R →+* integers (Qpbar p), UnramRoot p (g ⟨a, Patch.mem_R ha⟩ : Qpbar p)

/-- For a Gauss variable, find a map from the algebraic closure D taking
Xd there. Its induced valuation has Teichmüller specializations. -/
lemma rich_map {y : PX.C p} (hy : IsGauss (algebraMap ℚ _) y) :
    ∃ σ : PX.D →+* PX.C p, σ PX.Xd = y ∧ Rich p ⟨(integers _).comap σ⟩ PX.Xd := by
  obtain ⟨x, hx, hd⟩ := sequence (p := p)
  let E : Power p := Classical.ofNonempty
  obtain ⟨j, hj, e⟩ := embed_rat (fun i => (hx i).norm) hd E hy
  let := hy.evalRat.toAlgebra
  let σ : PX.D →ₐ[RatFunc ℚ] PX.C p := IsAlgClosed.lift
  let V := (integers _).comap σ.toRingHom
  refine ⟨σ.toRingHom, (σ.commutes _).trans hy.evalRat_X, ?_⟩
  let := j.toAlgebra
  have eq : V.comap (algebraMap (RatFunc ℚ) _) = (E.valuation (vals p)).comap j := by
    rw [e]
    ext a
    exact iff_of_eq (congrArg (· ∈ integers (PX.C p)) (σ.commutes a))
  obtain ⟨u, hu⟩ := RZ.embed_algebraic (RatFunc ℚ) eq
  exact fun U ha => patch_spec U ha hx E u.toRingHom hu.ge ((u.commutes _).trans hj)

end Detection

/-! ### Detection -/

open Detection

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I]
    {K : TraceKit S.base.line S.a} {p : ℕ} [Fact p.Prime] (T : BaseTransport S I K)
variable {l n : ℕ} {P : Planet S K p}

/-- At a planet with Teichmüller specializations, obtain rays to Teichmüller planets. -/
lemma teich_ray (hv : Atlas.Bounded P.v) (hr : Rich p P.v (P.xs.z n))
    {U : Patch P.v} (ha : P.xs.z n ∈ U.s)
    (e : OpenAt P (.narrow hv) U n) :
    ∃ (q : ClosedPt S p) (g : K.Arrow q.pt), Nonempty (Ray T e (q.planet g)) := by
  obtain ⟨k, hk⟩ := hr U ha
  obtain ⟨f, sq⟩ := Atlas.extend_narrow hv ((integers _).subtype.comp k)
  have un : UnramRoot p (f e.xn) := by
    change UnramRoot p ((f.comp ((Atlas.narrow hv).map U)) ⟨_, Patch.mem_R ha⟩)
    rw [sq]
    exact hk
  obtain ⟨xs, hx, hxs⟩ := un.exists_xs (n := n) (a := f e.x) (by rw [← map_pow, e.pow_xn])
  let q : ClosedPt S p := ⟨_, e.onPt.map f, xs, hxs⟩
  obtain ⟨g, r, _⟩ := exists_ray (q := q.pt) (w := ⟨integers _⟩) (xs := xs)
    T e f k sq.symm rfl hx.symm
  exact ⟨q, g, ⟨r⟩⟩

variable {T}

namespace Luminous

variable {s : Integ (belt (S := S) (K := K) (p := p)) l}
    (hs : Luminous T s)
    (hz : ∀ (q : ClosedPt S p) (g : K.Arrow q.pt), s ⟨_, q.mem g⟩ = 0)
include hs hz

lemma detect_at (hP : P ∈ belt) (hr : Rich p P.v (P.xs.z n))
    (σ : P.field →+* PX.C p) (hσ : ∀ x, x ∈ P.v.ring ↔ ‖σ x‖ ≤ 1) :
    PD.proj n (s ⟨P, hP⟩) = 0 := by
  have hv := Atlas.bounded_of_norm σ hσ p (norm_p_lt_one ..)
  obtain ⟨U, e, a, ha⟩ := hs hP (.narrow hv) n
  rw [← ha.final hP]
  by_contra hne
  have hx : P.xs.z n ∈ P.v.ring := (P.xs.restrict P.V hP.1 |>.z n).property
  obtain ⟨V, h, hx, hn⟩ := ((eventually_ge_atTop U).and ((Patch.eventually_s hx).and
    (Patch.preserve_period σ hσ (integers (Qpbar p)) hne (p_mem_maximalIdeal _ _)))).exists
  obtain ⟨q, g, ⟨r⟩⟩ := teich_ray T hv hr hx (e.step h)
  exact hn h r.right ((ha (q.mem g) (r.restrict e h)).trans (by rw [hz, map_zero]))

open Polynomial in
public lemma detect (g : K.Arrow (.gauss _ p)) (xs : PX.XRoot p) :
    s ⟨_, gauss_belt g xs⟩ = 0 := by
  refine PD.proj_ext fun n => ?_
  have hgauss := PX.isGauss_Xc p
  rw [← xs.z_pow n] at hgauss
  obtain ⟨σ, hσ, hr⟩ := rich_map (IsGauss.of_pow hgauss (NeZero.pos _))
  have hx : σ (PX.Xd^(p^n)) = PX.Xc p := by rw [map_pow, hσ, xs.z_pow]
  obtain ⟨ys, rfl⟩ := (RootsOf.bijective_map σ hx).2 xs
  have en : PX.Xd = ys.z n := σ.injective hσ
  rw [en] at hr
  let t : TracePt S.base.line := ⟨PX.D, PX.Xd^(p^n), by
    intro he
    exact (TracePt.gauss S.base.line p).ok (by
      change aeval (PX.Xc p) _ = 0
      rw [← hx, ← mapEval, he, map_zero])⟩
  let i : t.Hom (.gauss _ p) := ⟨σ, hx⟩
  obtain ⟨h, rfl⟩ := (K.bijective_change i).2 g
  let P : Planet S K p := ⟨t, ⟨(integers _).comap σ⟩, h, ys⟩
  have hP : P ∈ belt := by
    change ‖σ (PX.Xd^_)‖ ≤ 1 ∧ ‖σ (PX.Xd^_)⁻¹‖ ≤ 1
    rw [map_inv₀, hx, norm_inv, PX.norm_Xc, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  rw [← hs.map hP (gauss_belt (K.changePt i h) (ys.map σ hx)) i rfl (fun _ => rfl)
    (RZ.valuationMap σ le_rfl) (fun _ => rfl)]
  exact (PD.lower_map ..).trans (by
    change PD.map _ _ _ _ (PD.proj n _) = _
    rw [hs.detect_at hz hP hr σ (fun _ => Iff.rfl), map_zero, map_zero])

end Luminous

namespace Aura

public theorem detect (x y : Belt p T l)
    (h : ∀ q g, closed q g x = closed q g y)
    (g : K.Arrow (.gauss _ p)) (xs : PX.XRoot p) :
    test g xs x = test g xs y := by
  obtain ⟨n, s, hs⟩ := clear (x-y)
  have hz (q : ClosedPt S p) (k : K.Arrow q.pt) : Glow.ev (q.mem k) s = 0 := by
    apply BT.inj
    rw [← ev_of, ← hs, map_mul, map_sub]
    unfold closed at h
    rw [h, sub_self, mul_zero, map_zero]
  have hg : Glow.ev (gauss_belt g xs) s = 0 := (Glow.luminous s).detect hz _ _
  have he := congrArg (test g xs) hs
  rw [map_mul, map_pow, map_natCast, map_sub, test_of, hg, map_zero, mul_sub, sub_eq_zero] at he
  exact ((PA.qp_unit ..).pow n).mul_right_inj.mp he

end Aura

end OAI.NumberTheory.Transcendence.Deep.Rel
