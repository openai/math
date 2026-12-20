module

public import OAI.NumberTheory.Transcendence.TateAlgebra.MaximalIdeals
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Bounded powers in affinoid algebras

K locally compact here; T a Tate algebra; T₀ the unit ball; π a small
nonzero scalar. Suppose x in a quotient A of T is bounded by 1 on all
points over the algebraic closure. We show its powers have bounded lifts.

* The geometric series trick gives: for each m, (π x^m)^k has a lift
  of norm at most 1 for some k.
* For the upgrade from subexponential bounds, we give an elementary
  algebraic argument (`Rees.bounded`). Consider B=T₀[t,tx] inside
  the polynomial ring over A. B/π is noetherian, giving some d such that
  whenever π b is divisible by t^(n+d), b ∈ B, then t^n divides b.
  Hence we can also peel powers of π at a linear cost.
  Apply this to π^k (tx)^(mk), which is divisible by t^(mk). Get that
  t divides a power of tx (taking m=d+1), essentially an integral dependence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

namespace Rees

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

lemma noetherian_mod [Algebra R B] [Algebra.FiniteType R B] (p : R)
    [IsNoetherianRing (R ⧸ Ideal.span {p})] :
    IsNoetherianRing (B ⧸ Ideal.span {algebraMap R B p}) := by
  let Q := B ⧸ Ideal.span {algebraMap R B p}
  let f := Ideal.Quotient.lift (Ideal.span {p}) (algebraMap R Q) (by
    change Ideal.span {p} ≤ RingHom.ker _
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  let := f.toAlgebra
  have : IsScalarTower R (R ⧸ Ideal.span {p}) Q := .of_algebraMap_eq fun _ => rfl
  have := Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ Ideal.span {p}) Q
  exact Algebra.FiniteType.isNoetherianRing (R ⧸ Ideal.span {p}) Q

lemma kill [IsNoetherianRing B] (t : B) :
    ∃ d, ∀ n (c : B), t ^ (n+d) * c = 0 → t ^ d * c = 0 := by
  let f : ℕ →o Ideal B := ⟨fun n => LinearMap.ker (LinearMap.mulLeft B (t^n)),
    monotone_nat_of_le_succ fun n c h => by
      change t^(n+1) * c = 0
      change t^n * c = 0 at h
      rw [pow_succ',mul_assoc,h,mul_zero]⟩
  obtain ⟨d,hd⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  exact ⟨d, fun n c h => show c ∈ f d by rw [hd (n+d) (by omega)]; exact h⟩

lemma peel (p t : B) [IsNoetherianRing (B ⧸ Ideal.span {p})]
    (reg : IsLeftRegular p) :
    ∃ d, ∀ (k n : ℕ) (b : B), t^(n+k*d) ∣ p^k * b → t^n ∣ b := by
  let q := Ideal.Quotient.mk (Ideal.span {p})
  obtain ⟨d,hd⟩ := kill (q t)

  have kill (y) : q y = 0 ↔ p ∣ y :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  refine ⟨d, ?_⟩
  intro k n b
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ', mul_assoc]
    rintro ⟨c,hc⟩
    obtain ⟨a,ha⟩ : p ∣ t^d * c := by
      rw [← kill,map_mul,map_pow]
      apply hd (n+k*d)
      rw [← map_pow,← map_mul, ← hc, kill]
      exact dvd_mul_right _ _
    rw [pow_add, mul_assoc, ha, mul_left_comm _ p a] at hc
    exact ih ⟨a, reg hc⟩

open Polynomial

variable [Algebra R A]

lemma coeff_mem (x : A) (S : Submodule R A) {f : Polynomial A}
    (hf : f ∈ Algebra.adjoin R {X,X*C x}) :
    ∀ n a, (∀ j ≤ n, x^j * a ∈ S) → f.coeff n * a ∈ S := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    intro n a h
    rcases hf with rfl|e
    · rw [coeff_X]
      split
      · simpa using h 0 (by omega)
      · simp
    · subst_vars
      rw [coeff_mul_C, coeff_X]
      split
      · simpa using h 1 (by omega)
      · simp
  | algebraMap r =>
    intro n a h
    rw [Polynomial.algebraMap_apply, coeff_C]
    split
    · rw [← Algebra.smul_def]
      exact S.smul_mem r (by simpa using h 0 (by omega))
    · simp
  | add _ _ _ _ h h' =>
    intro n a e
    rw [coeff_add,add_mul]
    exact S.add_mem (h _ _ e) (h' _ _ e)
  | mul g f _ _ h h' =>
    intro n a e
    rw [coeff_mul, Finset.sum_mul]
    refine S.sum_mem ?_
    rintro ⟨i,j⟩ e'
    rw [mul_assoc]
    refine h _ _ fun k hk => ?_
    rw [mul_left_comm]
    refine h' _ _ fun l hl => ?_
    rw [← mul_assoc, ← pow_add]
    obtain rfl : i+j=n := Finset.mem_antidiagonal.mp e'
    exact e _ (by omega)

lemma bounded (p : R) [IsNoetherianRing (R ⧸ Ideal.span {p})]
    (hp : IsUnit (algebraMap R A p))
    (x : A)
    (h : ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧
      ((algebraMap R A p) * x^m)^k ∈ Set.range (algebraMap R A)) :
    ∃ d : ℕ, ∀ S : Submodule R A, (∀ i < d, x^i ∈ S) → ∀ i : ℕ, x^i ∈ S := by
  let B := Algebra.adjoin R ({X,X*C x} : Set (Polynomial A))
  let t : B := ⟨X, Algebra.subset_adjoin (by simp)⟩
  let y : B := ⟨X*C x, Algebra.subset_adjoin (by simp)⟩
  let ρ := algebraMap R B
  have : Algebra.FiniteType R B := .adjoin_of_finite (by simp)
  have := noetherian_mod (B := B) p
  have hp' : IsUnit (B.val (ρ p)) := by
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact hp.map _
  obtain ⟨d,hd⟩ := peel (ρ p) t (fun a b e => Subtype.ext (hp'.mul_left_cancel <|
    congrArg Subtype.val e))
  obtain ⟨k,hk,a,ha⟩ := h (d+1)
  let n := (d+1)*k
  have e : (ρ p)^k * y^n = t^n * ρ a := by
    apply Subtype.ext
    change ((algebraMap R (Polynomial A)) p)^k * (X*C x)^n = X^n * (algebraMap R _ a)
    rw [mul_pow, ← pow_mul] at ha
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, ha, mul_pow, mul_left_comm,
      map_mul,map_pow,map_pow]
  have htd : t ∣ y^n := by
    have := hd k k (y^n) (by rw [show k+k*d=n by dsimp [n]; ring,e]; exact dvd_mul_right ..)
    exact (dvd_pow_self t hk.ne').trans this
  have hn : 0 < n := Nat.mul_pos (by omega) hk
  refine ⟨n, fun S h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i n with h'|h'
    · exact h i h'
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨b,hb⟩ := htd.trans (pow_dvd_pow y h')
      have eq : (X * C x)^(i+1) = X * b.val := congrArg Subtype.val hb
      have he := congrArg (fun z => z.coeff (i+1)) eq
      rw [show x^(i+1) = b.val.coeff i by
        simpa [mul_pow,← map_pow] using he, ← mul_one (b.val.coeff i)]
      exact coeff_mem x S b.prop i 1 (fun j hj => by rw [mul_one]; exact ih _ (by omega))

end Rees

namespace T

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type}

def ints (ι : Type) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :
    Subring (T ι K 1) where
  carrier := {f | ‖f‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ha hb => (norm_add_le_max ..).trans (max_le ha hb)
  neg_mem' := fun h => (norm_neg _).le.trans h
  mul_mem' := fun ha hb => (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

lemma ints_noetherian [Finite ι] [ProperSpace K]
    (c : K) (hc : ‖c‖ ≤ 1) (pc : 0 < ‖c‖) :
    ∃ p : ints ι K, p.val = algebraMap K _ c ∧ IsNoetherianRing ((ints ι K) ⧸ Ideal.span {p}) := by
  let R := ints ι K
  let con (a : K) (ha : ‖a‖ ≤ 1) : R :=
    ⟨algebraMap K _ a, (norm_algebraMap' _ _).le.trans ha⟩
  let z (i : ι) : R := ⟨X i,(norm_X _).le⟩
  let q := Ideal.Quotient.mk (Ideal.span {con c hc})
  refine ⟨con c hc,rfl,?_⟩
  have close (f g : R) (h : ‖f.val - g.val‖ ≤ ‖c‖) : q f = q g := by
    rw [← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ⟨⟨c⁻¹ • (f.val - g.val),?_⟩,Subtype.ext ?_⟩)
    · change ‖_‖ ≤ 1
      rwa [norm_smul,norm_inv, inv_mul_le_iff₀ pc, mul_one]
    · change f.val - g.val = algebraMap K _ c * (c⁻¹ • _)
      rw [← Algebra.smul_def, smul_inv_smul₀ (norm_pos_iff.mp pc)]
  obtain ⟨t,ht,ft,cover⟩ := (isCompact_closedBall (0 : K) 1).finite_cover_balls pc
  let b (i : t) := con i.val (by simpa [Metric.closedBall] using ht i.prop)
  have := ft.fintype
  let S := Set.range (q ∘ b) ∪ Set.range (q ∘ z)
  have fin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let G := Algebra.adjoin ℤ S
  have co (a) (ha : ‖a‖ ≤ 1) : q (con a ha) ∈ G := by
    have mem := cover (show a ∈ _ by simpa [Metric.closedBall] using ha)
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at mem
    obtain ⟨u,hu,h⟩ := mem
    rw [close _ (b ⟨u,hu⟩) (by
      change ‖algebraMap K _ a - algebraMap K _ u‖ ≤ _
      rw [← map_sub,norm_algebraMap']
      exact h.le)]
    exact Algebra.subset_adjoin (.inl ⟨_, rfl⟩)

  have e : G = ⊤ := by
    refine top_unique (fun y _ => ?_)
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    have h d : ‖coeff d f.val‖ ≤ 1 :=
      ((by simpa using coeff_le f.val d) : ‖_‖ ≤ ‖f.val‖).trans f.prop
    obtain ⟨s,hs⟩ := ((hasSum f.val).eventually (Metric.ball_mem_nhds _ pc)).exists
    let g := ∑ d ∈ s, con _ (h d) * mon z d
    change q f ∈ G
    rw [← close g f (by
      change ‖R.subtype g - f.val‖ ≤ _
      simp only [g,map_sum,map_mul,map_mon]
      rw [dist_eq_norm] at hs
      simp only [Algebra.smul_def] at hs
      exact hs.le)]
    rw [map_sum]
    refine G.sum_mem fun d _ => ?_
    rw [map_mul,map_mon]
    exact G.mul_mem (co _ (h d)) (G.prod_mem fun i _ => G.pow_mem
      (Algebra.subset_adjoin (.inr ⟨i,rfl⟩)) _)
  have : Algebra.FiniteType ℤ (R ⧸ Ideal.span {con c hc}) :=
    ⟨⟨fin.toFinset, by simpa using e⟩⟩
  exact Algebra.FiniteType.isNoetherianRing ℤ (R ⧸ Ideal.span {con c hc})

variable [CompleteSpace K]

lemma nth_mul_rename (n : ℕ) (g : T (Option ι) K 1) (f : T ι K 1) :
    nth n (g * rename some f) = nth n g * f := by
  classical
  induction f using T.induction with
  | closed =>
    have := continuous_rename (K := K) (r := 1) (@some ι)
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' => rw [map_add,mul_add,map_add,h,h',mul_add]
  | monomial a d =>
    rw [map_smul,mul_smul_comm,map_smul,mul_smul_comm]
    congr 1
    induction g using T.induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ h h' => rw [add_mul,map_add,h,h',map_add,add_mul]
    | monomial b e =>
      let e' := d.optionElim 0
      have hr : rename (K := K) (r := 1) some (mon X d) = mon X e' := by
        rw [mon_option X e', map_mon]
        simp [e']
      have eo : (e + e').some = e.some + d := by ext; simp [e']
      rw [smul_mul_assoc, map_smul,hr,← mon_add,map_smul,nth,lift_mon,lift_mon,eo,mon_add]
      simp [e', ite_mul]

lemma nth_mul_X (n : ℕ) (g : T (Option ι) K 1) :
    nth n (g * X none) = if n=0 then 0 else nth (n-1) g := by
  classical
  induction g using T.induction with
  | closed => split_ifs <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h h' => rw [add_mul,map_add,h,h',map_add];split <;> simp
  | monomial a e =>
    have eo : (e + Finsupp.single none 1).some = e.some := by ext; simp
    rw [smul_mul_assoc,map_smul, show (X none : T (Option ι) K 1) =
      mon X (Finsupp.single none 1) by simp, ← mon_add, nth,lift_mon,eo]
    cases n <;> simp [nth,lift_mon]

variable [Finite ι]

omit [Finite ι] in
lemma tendsto_nth (g : T (Option ι) K 1) :
    Tendsto (fun n => nth n g) atTop (𝓝 0) := by
  have b n (f : T (Option ι) K 1) : ‖nth n f‖ ≤ ‖f‖ :=
    (norm_lift_le ..).trans (by simp)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s,hs⟩ := ((hasSum g).eventually (Metric.ball_mem_nhds _ hε)).exists
  let v := ∑ d ∈ s, coeff d g • mon (X (K := K) (r := 1)) d
  filter_upwards [eventually_gt_atTop (s.sup (fun d => d none))] with n hn
  have e : nth n v = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun d hd => by
      have nd : d none < n := (Finset.le_sup hd).trans_lt hn
      rw [map_smul,nth,lift_mon,ite_eq_right nd.ne,smul_zero]
  rw [← e,dist_comm,dist_eq_norm,← map_sub]
  rw [dist_eq_norm] at hs
  exact (b n _).trans_lt hs

variable {A : Type} [CommRing A] [Algebra K A]
variable {Ω : Type} [NormedField Ω] [NormedAlgebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

lemma geometric (p : T ι K 1 →ₐ[K] A) (hp : Function.Surjective p) {y : A}
    (hy : ∀ x : A →ₐ[K] Ω, ‖x y‖ < 1) :
    ∃ k : ℕ, 0 < k ∧ ∃ g : T ι K 1, ‖g‖ ≤ 1 ∧ p g = y ^ k := by
  obtain ⟨f,rfl⟩ := hp y
  let r := rename (K := K) (r := 1) (@some ι)
  let I := (RingHom.ker p).map r
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨g,hg⟩ : ∃ g, q g * (q (X none * r f)) = q g - 1 := by
    have u : IsUnit (1 - q (X none * r f)) := by
      apply (Aff.of_ball (s := .rigid) q (Ideal.Quotient.mkₐ_surjective _ I)).isUnit (Ω := Ω)
      intro x
      let z := (x.comp q).comp r
      obtain ⟨w,hw⟩ : ∃ w : A →ₐ[K] Ω, w.comp p = z := by
        refine ⟨_, p.liftOfSurjective_comp hp z ?_⟩
        intro a ha
        change x (q (r a)) = 0
        have : q (r a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem r ha)
        rw [this,map_zero]
      rw [map_sub,map_one,map_mul,map_mul]
      have h : ‖z f‖ < 1 := hw ▸ hy w
      refine sub_ne_zero.mpr (Ne.symm (ne_of_apply_ne norm (ne_of_lt ?_)))
      rw [norm_mul,norm_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Flavor.point_norm (s := .rigid) (x.comp q) none)).trans_lt h
    obtain ⟨a,e⟩ := isUnit_iff_exists_inv'.mp u
    obtain ⟨g,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K I) a
    rw [mul_sub,mul_one, sub_eq_iff_eq_add] at e
    exact ⟨g,(eq_sub_of_add_eq' e.symm)⟩
  have rel (n) : p (nth n g) =
      p (nth n (g * (X none * r f) + 1)) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have mem : g - (g * (X none * r f) + 1) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (show q _ = 0 by rw [map_sub,map_add,map_mul,hg,map_one,sub_add_cancel,sub_self])
    generalize g - _ = b at mem ⊢
    suffices ∀ a, p (nth n (a*b)) = 0 from by simpa using this 1
    change b ∈ Submodule.span _ (r '' RingHom.ker p) at mem
    induction mem using Submodule.span_induction with
    | mem b h =>
      obtain ⟨c,hc,rfl⟩ := h
      intro a
      dsimp only [r]
      rw [nth_mul_rename,map_mul,RingHom.mem_ker.mp hc,mul_zero]
    | zero => simp
    | add _ _ _ _ h h' =>
      intro a
      rw [mul_add,map_add,map_add,h,h',add_zero]
    | smul a _ _ h =>
      intro c
      rw [smul_eq_mul, ← mul_assoc,h]
  have val (n) : p (nth n g) = (p f)^n := by
    induction n with
    | zero =>
      rw [rel,map_add,← mul_assoc,nth_mul_rename,nth_mul_X,ite_eq_left rfl,zero_mul,zero_add]
      rw [← mon_zero X, nth,lift_mon]
      simp
    | succ n ih =>
      rw [rel,map_add,← mul_assoc,nth_mul_rename,nth_mul_X,ite_eq_right (Nat.succ_ne_zero n),
        Nat.add_sub_cancel,map_add,map_mul,ih,pow_succ]
      rw [← mon_zero X,nth,lift_mon]
      simp
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and ((tendsto_nth g).norm.eventually
    (ge_mem_nhds (by simp : ‖(0 : T ι K 1)‖ < 1)))).exists
  exact ⟨k,hk,_,h,val k⟩

lemma bounded_powers [ProperSpace K] (p : T ι K 1 →ₐ[K] A) (hp : Function.Surjective p)
    {y : A} (hy : ∀ x : A →ₐ[K] Ω, ‖x y‖ ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ g, p g = y^n ∧ ‖g‖ ≤ C := by
  obtain ⟨c,pc,hc⟩ := NormedField.exists_norm_lt K zero_lt_one
  obtain ⟨t,ht,hN⟩ := ints_noetherian (ι := ι) c hc.le pc
  let R := ints ι K
  let := (p.toRingHom.comp R.subtype).toAlgebra
  let q := algebraMap R A
  have e : q t = algebraMap K A c := by change p t.val = _; rw [ht, p.commutes]
  have u : IsUnit (q t) := by
    rw [e]
    exact (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp pc)).map _
  obtain ⟨d,hd⟩ := Rees.bounded t u y (fun m => by
    have ym (x : A →ₐ[K] Ω) : ‖x (q t * y^m)‖ < 1 := by
      rw [e,map_mul,x.commutes,map_pow, norm_mul,norm_pow,norm_algebraMap']
      exact (mul_le_of_le_one_right pc.le (pow_le_one₀ (norm_nonneg _) (hy x))).trans_lt hc
    obtain ⟨k,hk,g,hg,eq⟩ := geometric p hp ym
    exact ⟨k,hk,⟨g,hg⟩,eq⟩)

  choose g hg using fun i : ℕ => hp (y ^ i)
  let C := ∑ i ∈ Finset.range d, ‖g i‖
  let S : Submodule R A := {
    carrier := {b | ∃ f, p f = b ∧ ‖f‖ ≤ C}
    zero_mem' := ⟨0,map_zero _, by rw [norm_zero]; unfold C; positivity⟩
    add_mem' := by
      rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
      exact ⟨a+b,map_add ..,(norm_add_le_max ..).trans (max_le ha hb)⟩
    smul_mem' := by
      rintro a _ ⟨b,rfl,hb⟩
      exact ⟨a.val * b, map_mul p .., (norm_mul_le ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) a.prop).trans hb)⟩ }
  exact ⟨C,hd S (fun i hi => ⟨g i,hg i,
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hi)⟩)⟩

end T

end OAI.NumberTheory.Transcendence.TateAlgebra
