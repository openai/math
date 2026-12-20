module

public import OAI.NumberTheory.Transcendence.TateAlgebra.MaximalIdeals
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.Nakayama

/-!
# Normality

A commutative algebra argument for normality of Tate algebras.
Suppose R is a noetherian domain. For each maximal ideal m suppose
there is nonzero x∈m cutting out a completely integrally closed domain.
We deduce the same property of R, hence normality.
Applied to the Tate algebras by induction.

For b/d integral, we can arrange that d is a denominator
for *all* powers. We want d∣b. Check at m.
If x∣d we can cancel x; finish inductively.
Otherwise mod x the fraction maps to an element of R/x.
Thus b/d = c + x b'/d; new fraction b'/d retains
good denominator property since x∤d. Finish by Nakayama.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Normal

variable {R S : Type} [CommRing R] [CommRing S]

/-- `Good d b`: d is a good denominator for b/d, in that it is
also a denominator for all powers. -/
def Good (d b : R) : Prop :=
  ∀ n : ℕ, d ^ n ∣ d * b ^ n

def Closed (R : Type) [CommRing R] : Prop :=
  ∀ d b : R, d ≠ 0 → Good d b → d ∣ b

theorem Good.map (f : R →+* S) {d b} (h : Good d b) : Good (f d) (f b) :=
  fun n => by simpa using map_dvd f (h n)

theorem closed_field (K : Type) [Field K] : Closed K :=
  fun _ _ h _ => (isUnit_iff_ne_zero.mpr h).dvd

theorem closed_of_equiv (e : R ≃+* S) (h : Closed S) : Closed R := by
  intro d b hd hb
  have := h (e d) (e b) ((map_ne_zero_iff _ e.injective).mpr hd) (hb.map (e : R →+* S))
  simpa using map_dvd e.symm this

variable {d b x : R}

lemma Good.shift (h : Good d b) (c : R) : Good d (b + d*c) := by
  intro n
  rw [add_pow, Finset.mul_sum]
  refine Finset.dvd_sum fun i hi => ?_
  rw [← mul_assoc, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  conv_lhs => rw [← Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), pow_add]
  exact mul_dvd_mul (h _) (pow_dvd_pow_of_dvd (dvd_mul_right ..) _)

variable [IsDomain R]

lemma Good.peel (p : Prime x) (nd : d ≠ 0) (h : Good (x*d) b) :
    ∃ c, b = x*c ∧ Good d c := by
  have nz := mul_ne_zero p.ne_zero nd
  obtain ⟨c, rfl⟩ : x ∣ b := by
    have h2 := h 2
    rw [sq, mul_dvd_mul_iff_left nz] at h2
    exact p.dvd_of_dvd_pow ((dvd_mul_right ..).trans h2)
  refine ⟨c, rfl, fun n => ?_⟩
  obtain ⟨q, hq⟩ := h n
  obtain ⟨r, hr⟩ := h (n+n)
  have s : q^2 = (x*d)*r := by
    apply mul_left_cancel₀ (pow_ne_zero (n+n) nz)
    rw [mul_left_comm _ (x*d), ← hr, sq, pow_add, mul_mul_mul_comm _ _ q q, ← hq]
    rw [pow_add]; ring
  obtain ⟨t, rfl⟩ : x ∣ q := p.dvd_of_dvd_pow (by rw [s]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  refine ⟨t, mul_left_cancel₀ (pow_ne_zero (n+1) p.ne_zero) ?_⟩
  rw [mul_pow, mul_pow] at hq
  rw [pow_succ]
  calc
    _ = x*d*(x^n*c^n) := by ring
    _ = _ := by rw [hq]; ring

lemma Good.cancel (p : Prime x) (nd : ¬x ∣ d) (h : Good d (x*b)) : Good d b := by
  intro n
  obtain ⟨q, hq⟩ := h n
  rw [mul_pow, mul_left_comm] at hq
  obtain ⟨r, rfl⟩ := p.pow_dvd_of_dvd_mul_left n
    (mt (p.dvd_of_dvd_pow (n := n)) nd) ⟨_, hq.symm⟩
  exact ⟨r, mul_left_cancel₀ (pow_ne_zero n p.ne_zero) (by rw [hq, mul_left_comm])⟩

theorem closed_step [IsNoetherianRing R] (slice : ∀ m : Ideal R, m.IsMaximal →
    ∃ x ∈ m, Prime x ∧
      ∃ (S : Type) (_ : CommRing S) (f : R →+* S), Function.Surjective f ∧
        (∀ a, f a = 0 ↔ x ∣ a) ∧ Closed S) :
    Closed R := by
  intro d
  induction hI : (Ideal.span {d}) using WellFoundedGT.induction generalizing d with
  | ind I ih =>
    subst I
    intro b hd hb
    let I := Ideal.span {d}
    let J := Submodule.comap (LinearMap.mulRight R b) I
    suffices 1 ∈ J by
      have : 1*b ∈ I := this
      rw [one_mul] at this
      exact Ideal.mem_span_singleton.mp this
    by_contra h
    obtain ⟨m, mm, le⟩ := Ideal.exists_le_maximal J (by rintro e; rw [e] at h; exact h trivial)
    obtain ⟨x, xm, p, S, s, f, surj, ker, cl⟩ := slice m mm
    by_cases dv : x ∣ d
    · obtain ⟨d', rfl⟩ := dv
      have nd := right_ne_zero_of_mul hd
      obtain ⟨c, rfl, hc⟩ := Good.peel p nd hb
      have dd := ih (Ideal.span {d'}) (Ideal.span_singleton_lt_span_singleton.mpr
        ⟨nd, x, p.not_isUnit, mul_comm ..⟩) d' rfl c nd hc
      exact h (show 1*(x*c) ∈ I from Ideal.mem_span_singleton.mpr
        (by rw [one_mul]; exact mul_dvd_mul_left x dd))
    let P := Ideal.span {a | Good d a}
    have bound : P ≤ I ⊔ m*P := by
      rw [show P = Ideal.span _ from rfl, Ideal.span_le]
      intro a ha
      obtain ⟨z, hz⟩ := cl _ _ (mt (ker d).mp dv) (Good.map f ha)
      obtain ⟨c, rfl⟩ := surj z
      obtain ⟨a', e⟩ : x ∣ a + d * -c :=
        (ker _).mp (by rw [map_add, map_mul, map_neg, hz, mul_neg, add_neg_cancel])
      have : Good d a' := Good.cancel p dv (e ▸ Good.shift ha (-c))
      exact Submodule.mem_sup.mpr ⟨d*c, Ideal.mem_span_singleton.mpr (dvd_mul_right ..),
        x*a', Ideal.mul_mem_mul xm (Ideal.subset_span this), by rw [← e, mul_neg]; ring⟩
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := m)
      (IsNoetherian.noetherian P) le_rfl bound
    have : r ∈ m := le (hr' (Submodule.smul_mem_pointwise_smul b r P (Ideal.subset_span hb)))
    apply mm.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using m.sub_mem this hr

theorem normal (h : Closed R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨d, nd, h⟩ := hz.isAlmostIntegral
  obtain ⟨b, hb⟩ := h 1
  rw [pow_one, Algebra.smul_def] at hb
  have inj := IsFractionRing.injective R (FractionRing R)
  have ne := nonZeroDivisors.ne_zero nd
  have g : Good d b := by
    intro n
    obtain ⟨c, hc⟩ := h n
    exact ⟨c, inj (by rw [map_mul, map_mul, map_pow, map_pow, hb, hc, mul_pow, Algebra.smul_def,
      mul_left_comm])⟩
  obtain ⟨y, rfl⟩ := ‹Closed R› _ _ ne g
  rw [map_mul] at hb
  exact ⟨y, mul_left_cancel₀ ((map_ne_zero_iff _ inj).mpr ne) hb⟩

open TateAlgebra TateAlgebra.Flavor

variable {ι K : Type} [Finite ι] [NontriviallyNormedField K] [IsUltrametricDist K]

open Filter Topology

omit [Finite ι] in
lemma pick [LinearOrder ι] (f : T ι K 1) (hf : f ≠ 0) :
    ∃ i, ‖T.coeff i f‖ = ‖f‖ ∧
      ∀ j, ‖T.coeff j f‖ = ‖f‖ → toLex j ≤ toLex i := by
  have h : ¬ ‖f‖ ≤ 0 := (norm_pos_iff.mpr hf).not_ge
  rw [T.norm_le_iff, not_forall] at h
  obtain ⟨d, hd⟩ := h
  let a j := ‖T.coeff j f‖
  have td : Tendsto a cofinite (𝓝 0) := by simpa using f.decay
  have fin {b : ℝ} (hb : 0 < b) : Set.Finite {i | ¬ a i < b} :=
    td (gt_mem_nhds hb)
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image _ a (fin (show 0 < a d by simpa [a] using hd))
    ⟨d, lt_irrefl _⟩
  have e : a i = ‖f‖ := by
    refine le_antisymm (by simpa using T.coeff_le f i) (T.norm_le_iff.mpr fun j => ?_)
    suffices a j ≤ a i from by simpa
    by_cases hj : a j < a d
    · exact hj.le.trans (le_of_not_gt hi)
    exact hmax _ hj
  exact Set.exists_max_image {j | a j = ‖f‖} toLex
    ((fin (norm_pos_iff.mpr hf)).subset (fun _ hj => not_lt_of_ge (ge_of_eq hj))) ⟨i, e⟩

omit [Finite ι] in
lemma normMul : NormMulClass (T ι K 1) := by
  constructor
  intro f g
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨i, hi, ii⟩ := pick f hf
  obtain ⟨j, hj, jj⟩ := pick g hg
  refine MvPowerSeries.gaussNorm_mul_eq_mul norm (fun _ => 1) (T.series f) (T.series g)
    f.hasGaussNorm g.hasGaussNorm (f*g).hasGaussNorm norm_nonneg norm_zero
    IsUltrametricDist.norm_add_le_max norm_mul norm_neg (fun _ => norm_eq_zero.mp)
    (fun _ => zero_lt_one) ⟨i, j, ?_, ?_, ?_⟩
  · simpa [MvPowerSeries.AchievesGaussNorm] using! hi
  · simpa [MvPowerSeries.AchievesGaussNorm] using! hj
  rintro ⟨i', j'⟩ mem ne
  rw [norm_mul]
  change ‖T.coeff i' f‖ * ‖T.coeff j' g‖ < ‖T.coeff i f‖ * ‖T.coeff j g‖
  rw [hi, hj]
  have a : ‖T.coeff i' f‖ ≤ ‖f‖ := by simpa using T.coeff_le f i'
  have b : ‖T.coeff j' g‖ ≤ ‖g‖ := by simpa using T.coeff_le g j'
  rcases a.eq_or_lt with e|e
  · rw [e]
    refine mul_lt_mul_of_pos_left (b.lt_of_ne fun e' => ne ?_) (norm_pos_iff.mpr hf)
    have sum : i'+j' = i+j := Finset.mem_antidiagonal.mp mem
    have : i' = i := by
      apply toLex.injective
      refine (ii _ e).eq_of_not_lt ?_
      intro h
      have := add_lt_add_of_lt_of_le h (jj _ e')
      rw [← toLex_add, ← toLex_add, sum] at this
      exact lt_irrefl _ this
    subst i'
    exact congrArg _ (add_left_cancel sum)
  · exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right e (norm_pos_iff.mpr hg))

attribute [local instance] normMul

omit [Finite ι] in
lemma domain : IsDomain (T ι K 1) :=
  NoZeroDivisors.to_isDomain _

attribute [local instance] domain
variable [CompleteSpace K] [IsAlgClosed K]

omit [IsAlgClosed K] [CompleteSpace K] in
lemma aff : Aff rigid K (T ι K 1) := Aff.ball (s := rigid)

lemma closed_tate : Closed (T ι K 1) := by
  refine W.varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e h
    exact closed_of_equiv (T.renameEquiv e).symm.toRingEquiv h
  · exact closed_of_equiv T.emptyEquiv.symm.toRingEquiv (closed_field K)
  · intro κ _ ih
    apply closed_step
    intro m hm
    obtain ⟨y, rfl⟩ := aff.exists_ker (Ω := K) m hm
    let c := y (T.X none)
    have bound : ‖c‖ ≤ 1 := Flavor.point_norm (s := rigid) y none
    let x : T (Option κ) K 1 := T.X none - algebraMap K _ c
    let u (i : Option κ) : T κ K 1 := i.elim (algebraMap K _ c) T.X
    have b i : ‖u i‖ ≤ (1 : Radius) := by
      cases i with
      | none => exact (norm_algebraMap' _ _).le.trans bound
      | some i => exact (T.norm_X i).le
    let f := T.eval (K := K) b
    let g := T.rename (K := K) (r := 1) (@some κ)
    have e : f.comp g = .id _ _ := by
      refine aff.hom_ext (t := rigid) (fun i => ?_)
      change f (g (T.X i)) = _
      rw [T.rename_X, T.eval_X]
      rfl
    have ker a : f a = 0 ↔ x ∣ a := by
      let q := Ideal.Quotient.mkₐ K (Ideal.span {x})
      have hz : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have e' : q = q.comp (g.comp f) := by
        refine (aff.quotient _).hom_ext (t := rigid) (fun i => ?_)
        change q (T.X i) = q (g (f (T.X i)))
        rw [T.eval_X]
        cases i with
        | none =>
          rw [show g (u none) = _ from g.commutes c]
          rwa [← sub_eq_zero, ← map_sub]
        | some i => rw [show u (some i) = T.X i from rfl, T.rename_X]
      constructor
      · intro h
        refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (show q a = 0 from ?_))
        rw [e', AlgHom.comp_apply, AlgHom.comp_apply, h, map_zero, map_zero]
      · rintro ⟨v, rfl⟩
        rw [map_mul]
        have : f x = 0 := by rw [map_sub, f.commutes, T.eval_X]; exact sub_self _
        rw [this, zero_mul]
    have mem : x ∈ RingHom.ker y :=
      RingHom.mem_ker.mpr (by rw [map_sub, y.commutes]; exact sub_self _)
    refine ⟨x, mem, ⟨?_, ?_, ?_⟩, _, _, f.toRingHom, (fun z => ⟨g z, DFunLike.congr_fun e z⟩), ker, ih⟩
    · intro h
      have all (d : K) (hd : ‖d‖ ≤ 1) : d = c := by
        let z := T.eval (K := K) (r := 1) (fun _ : Option κ => hd)
        have : z x = 0 := h.symm ▸ map_zero z
        rw [map_sub, T.eval_X, z.commutes] at this
        exact sub_eq_zero.mp this
      exact zero_ne_one ((all 0 (by simp)).trans (all 1 (by simp)).symm)
    · intro h
      exact (h.map y).ne_zero mem
    · intro a a'
      rw [← ker, ← ker, ← ker, map_mul]
      exact mul_eq_zero.mp

theorem tate : IsIntegrallyClosed (T ι K 1) :=
  normal closed_tate

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Normal
