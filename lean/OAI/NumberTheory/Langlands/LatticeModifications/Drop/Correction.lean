module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Extension
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Membership
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Average
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Affine descent for bounded Witt lattices

Proof via averaging a correction over a generic point.
Final result `descent`; stronger extension property `extends_bot`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop

open AG Function

open _root_.WittVector WittVector Ideal Filter

variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}

local notation "W" => WittVector p
local notation "T" => teichmuller p
local notation "V" R => Fin n → WittVector p R

private lemma pow_dvd_sub {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p] (x y : W R) (d : ℕ)
    (h : ∀ i < d, x.coeff i = y.coeff i) :
    (p : W R) ^ d ∣ x-y := by
  have e : truncate d x = truncate d y := by
    ext i; exact h i i.2
  rw [pow_dvd, ← mem_ker_truncate, RingHom.mem_ker, map_sub, e, sub_self]

variable {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
variable {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p]
variable [Algebra A B]
variable {d : ℕ} {M : Matrix (Fin n) (Fin n) (WittVector p B)}
variable {E : Type} [Field E] [Algebra A E]

/-- Near a bad locus `t=0`, an extension `v` already good there admits
divided corrections at the geometric point. -/
private lemma correction [IsAlgClosed E]
    (m : Form A d M) (t : A) (v : V A)
    (hv : Good M ((RingHom.ker (algebraMap A E) ⊔ span {t}).radical) v) :
    ∃ k : ℕ, ∃ b : V B, ∀ σ : B →ₐ[A] E,
      go (algebraMap A E) v +
        (T (algebraMap A E (rt p k t)))^(d+1) • go σ.toRingHom b ∈ cols M σ.toRingHom := by
  have := ZeroCast.algebra A E p
  have := ZeroCast.charP E p
  have := perfect_geo (p := p) E
  let f := algebraMap A B
  let I := RingHom.ker (algebraMap A E)
  let N := (d+1) * p ^ d
  let Q := I.map f ⊔ span {f (t ^ N)}
  have le : (I ⊔ span {t}).radical ≤ Q.radical.comap f := by
    rw [comap_radical]
    refine (radical_mono (show I ⊔ span {t} ≤ (Q.comap f).radical from
      sup_le ?_ ((span_singleton_le_iff_mem _).mpr ?_))).trans (radical_idem _).le
    · exact (Ideal.map_le_iff_le_comap.mp le_sup_left).trans le_radical
    · exact ⟨N, (span_singleton_le_iff_mem Q).mp le_sup_right⟩
  obtain ⟨w, hw⟩ := hv.solve m (radical_isRadical _) le
  -- Difference is supported in the ideal up to radical.
  let u := M.mulVec w - go f v
  have hz (i : Fin n) (j : ℕ) : (u i).coeff j ∈ Q.radical := by
    let q := Ideal.Quotient.mk Q.radical
    have e : WittVector.map q (u i) = 0 := by
      unfold u
      rw [Pi.sub_apply, map_sub, sub_eq_zero]
      exact congrFun hw i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa using congrArg (·.coeff j) e
  have : ∀ᶠ k in atTop, ∀ i (j : Fin d), (u i).coeff j ^ p ^ k ∈ Q := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    obtain ⟨r, hr⟩ := hz i j
    filter_upwards [eventually_ge_atTop r] with k hk
    have hlt : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    exact Q.mem_of_dvd (pow_dvd_pow _ (hk.trans hlt.le)) hr
  obtain ⟨k, hk⟩ := this.exists
  let δ := algebraMap A E (rt p k t)
  have hd (i : Fin n) (j : ℕ) : ∃ y : B, j < d →
      ∀ σ : B →ₐ[A] E, σ ((u i).coeff j) = (δ ^ (d+1)) ^ p ^ j * σ y := by
    by_cases hj : j < d
    · obtain ⟨a, ha, z, hz', h⟩ := Submodule.mem_sup.mp (hk i ⟨j, hj⟩)
      have hdiv : f (t ^ ((d+1) * p ^ j)) ∣ z :=
        dvd_trans (map_dvd f (pow_dvd_pow _ (Nat.mul_le_mul_left _ (pow_le_pow_right₀
          (Fact.out : p.Prime).one_lt.le hj.le)))) (mem_span_singleton.mp hz')
      obtain ⟨x, rfl⟩ := hdiv
      refine ⟨rt p k x, fun _ σ ↦ ?_⟩
      have vanished : I.map f ≤ RingHom.ker σ.toRingHom :=
        Ideal.map_le_iff_le_comap.mpr fun b hb ↦ (σ.commutes b).trans hb
      apply iterateFrobenius_inj E p k
      dsimp only [Fin.val_mk] at h
      rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← h,
        map_add, show σ a = 0 from vanished ha, zero_add, map_mul,
        σ.commutes, mul_pow, ← map_pow σ, rt_pow,
        ← pow_mul δ, pow_right_comm δ, ← map_pow, rt_pow, map_pow]
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  -- Assemble the divided difference mod p^d.
  choose b hb using hd
  let b' : V B := fun i ↦ .mk' (b i)
  refine ⟨k, b', fun σ ↦ ?_⟩
  have first : go σ.toRingHom u - (T δ)^(d+1) • go σ.toRingHom b' ∈ cols M σ.toRingHom := by
    refine cols_large _ m.det _ _ fun i ↦ pow_dvd_sub _ _ _ fun j hj ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, ← map_pow, coeff_teichmuller_mul]
    exact hb i j hj σ
  have src : go σ.toRingHom (M.mulVec w) ∈ cols M σ.toRingHom :=
    ⟨_, (go_mulVec ..).symm⟩
  have e : go σ.toRingHom u = go σ.toRingHom (M.mulVec w) - go (algebraMap A E) v := by
    funext i
    dsimp [u, go]
    rw [map_sub]
    congr 1
    ext
    exact σ.commutes _
  rw [e, sub_sub] at first
  simpa only [sub_sub_cancel] using (cols M σ.toRingHom).sub_mem src first

omit [ZeroCast A p] [PerfectRing A p] in
private lemma go_add_smul {R : Type} [CommRing R] (f : A →+* R) (v : V A) (c : W A) (y : V A) :
    go f (v + c • y) = go f v + WittVector.map f c • go f y := by
  funext i; simp [go]

variable [IsAlgClosed E]
local notation "α" => algebraMap A E
local notation "rα" => WittVector.map (algebraMap A E)

omit [PerfectRing A p] [ZeroCast B p] [PerfectRing B p] in
/-- Average algebra: D is a lift of the first digit of the total trace
weight a. Thus (D-a)^d kills the cokernel. -/
private lemma average
    (m : Form A d M) (x : B →ₐ[A] E) (δ : A) (ne : α δ ≠ 0)
    (a : W A) (ha : constantCoeff (rα a) = α δ)
    (v y : V A) (ht : rα a • go α v + (T (α δ))^(d+1) • go α y ∈ cols M x.toRingHom)
    (J : Ideal A) (hj : δ ∈ J) :
    ∃ u : V A, go α u ∈ cols M x.toRingHom ∧ Close J u v := by
  have := ZeroCast.algebra A E p
  have := perfect_geo (p := p) E
  let D := T (α δ)
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (T δ) (T δ - a) d
  refine ⟨v + (T δ * c) • y, ?_, ?_⟩
  · have hu : IsUnit D := (isUnit_iff_ne_zero.mpr ne).map T
    have pdvd : (p : W E) ∣ D - rα a := by
      have : constantCoeff (D - rα a) = 0 := by
        rw [map_sub, ha]
        exact sub_eq_zero.mpr (teichmuller_coeff_zero p _)
      have := (pow_dvd (D - rα a) 1).mpr (by
        intro i hi
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        assumption)
      rwa [pow_one] at this
    let S := cols M x.toRingHom
    have herr : (D - rα a)^d • go α v ∈ S :=
      cols_large _ m.det _ _ fun _ ↦ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pdvd d) _
    rw [sub_sub_cancel] at hc
    apply congrArg rα at hc
    rw [map_sub, map_pow, map_pow, map_sub, map_teichmuller, map_mul] at hc
    apply (S.smul_mem_iff_of_isUnit (hu.pow d)).mp
    rw [go_add_smul, map_mul, map_teichmuller, smul_add, smul_smul,
      ← mul_assoc, ← pow_succ, mul_comm (D^(d+1)), sub_eq_iff_eq_add.mp hc,
      add_smul, add_right_comm, mul_comm (rα a), ← smul_smul, ← smul_smul, ← smul_add]
    exact S.add_mem (S.smul_mem _ ht) herr
  · rw [Close, go_add_smul, map_mul, map_teichmuller, Ideal.Quotient.eq_zero_iff_mem.mpr hj,
      teichmuller_zero, zero_mul, zero_smul, add_zero]

private lemma prime_step (roof : Roof p A B) (m : Form A d M) (cond : Conducts A E)
    (step : ∀ L : Ideal A, L.IsRadical → RingHom.ker α < L → Extends M L) :
    Extends M (RingHom.ker α) := by
  classical
  intro J hJ v₀ hv₀
  by_cases h : J ≤ RingHom.ker α
  · exact ⟨v₀, hv₀.mono h, rfl⟩
  have := roof.finite (E := E)
  let := Fintype.ofFinite (B →ₐ[A] E)
  have := roof.nonempty (E := E)
  obtain ⟨x⟩ := ‹Nonempty (B →ₐ[A] E)›
  obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp h
  obtain ⟨t, hst, net, hg⟩ := roof.weights cond s hs'
  -- First extend, over the locus t = 0.
  have lt : RingHom.ker α < (RingHom.ker α ⊔ span {t}).radical :=
    lt_of_le_not_ge (le_trans le_sup_left le_radical) fun le ↦
      net ((span_singleton_le_iff_mem _).mp ((le_trans le_sup_right le_radical).trans le))
  obtain ⟨v, hv, ev⟩ := step _ (radical_isRadical _) lt J hJ v₀ hv₀
  obtain ⟨k, b, hb⟩ := correction m t v hv
  -- Trace the correction.
  obtain ⟨g, cg, tg⟩ := hg k
  obtain ⟨a, ha⟩ := tg 1
  simp only [map_one, mul_one] at ha
  choose y hy using fun i ↦ tg (b i)
  have ey : go α y = ∑ σ, g σ • go σ.toRingHom b := by
    funext i
    rw [Finset.sum_apply]
    exact hy i
  let δ := rt p k t
  have ne : α δ ≠ 0 := by
    intro e
    apply net
    rw [← rt_pow k t (p := p), map_pow, e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hj : δ ∈ J :=
    hJ ⟨p ^ k, by unfold δ; rw [rt_pow]; exact J.mem_of_dvd hst hs⟩
  rw [← ha] at cg
  have ht : rα a • go α v + (T (α δ))^(d+1) • go α y ∈ cols M x.toRingHom := by
    rw [ha, ey, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [smul_comm ((T _)^_) (g σ), ← smul_add]
    apply Submodule.smul_mem
    exact m.constant σ.toRingHom x.toRingHom
      (RingHom.ext fun z ↦ (σ.commutes z).trans (x.commutes z).symm) _ (hb σ)
  obtain ⟨u, hu, eu⟩ := average m x δ ne a cg v y ht J hj
  refine ⟨u, ?_, Eq.trans eu ev⟩
  have := roof.integral
  have ex : x.toRingHom.comp (algebraMap A B) = α := RingHom.ext x.commutes
  rw [← ex]
  rw [← ex] at hu
  intro K _ _ f
  exact good_of_geo m x.toRingHom u hu f

include p in
private lemma radical_bot : (⊥ : Ideal A).IsRadical := by
  rintro x ⟨k, hk⟩
  have hlt : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hz : x ^ p ^ k = 0 := (⊥ : Ideal A).mem_of_dvd (pow_dvd_pow _ hlt.le) hk
  apply congrArg (rt p k) at hz
  rw [map_pow, rt_pow, map_zero] at hz
  exact hz

/-- Every vector over a closed subset satisfying the lattice condition
there lifts to a global vector satisfying the lattice condition. -/
lemma extends_bot [TopologicalSpace.NoetherianSpace (PrimeSpectrum A)]
    (roof : Roof p A B) (m : Form A d M) : Extends M (⊥ : Ideal A) := by
  refine extends_induction (fun I _ ↦ ?_) ⊥ (radical_bot (p := p))
  apply geometric p I
  intro F _ _ _ e c
  rw [← e]
  exact prime_step roof m c

theorem descent : Descent := by
  intro p n _ A _ _ _ _ B _ _ _ roof d M m K _ _ x hx v hv
  have := roof.integral
  have := ZeroCast.algebra A B p
  obtain ⟨w, rfl⟩ := go_surjective hx v
  obtain ⟨u, hu, e⟩ := extends_bot roof m _
    (RingHom.ker_isPrime (x.comp (algebraMap A B))).isRadical w (good_of_geo m x w hv)
  refine ⟨u, e.go_eq _ le_rfl, ?_⟩
  obtain ⟨z, hz⟩ := hu.solve m (radical_bot (p := p)) bot_le
  exact ⟨z, hz.go_eq (RingHom.id _) bot_le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop
