module

public import OAI.NumberTheory.Transcendence.TateAlgebra.PowerBounded
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Universal mapping property

K locally compact. The Tate algebra represents power-bounded tuples
in affinoid algebras. Likewise for dagger. We phrase boundedness as
norm ≤1 on geometric points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

section

variable {K R S : Type} [NontriviallyNormedField K] [NormedCommRing R] [NormedCommRing S]
  [NormedAlgebra K R] [NormedAlgebra K S]

variable (f : R →ₐ[K] S) (iso : Isometry f) (dense : DenseRange f) (I : Ideal R)

include dense

lemma mapIdeal_subset :
    ((I.map f : Ideal S) : Set S) ⊆ closure (f '' I) := by
  intro y hy
  change y ∈ Submodule.span S (f '' I) at hy
  let H := (I.restrictScalars K).map f.toLinearMap
  change y ∈ H.topologicalClosure
  induction hy using Submodule.span_induction with
  | mem _ h => exact H.le_topologicalClosure h
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul a x _ h =>
    change a * x ∈ _
    refine dense.induction_on a (H.isClosed_topologicalClosure.preimage (by fun_prop))
      (fun r => ?_)
    refine closure_minimal ?_ (H.isClosed_topologicalClosure.preimage
      (continuous_const.mul continuous_id)) h
    rintro _ ⟨y,hy,rfl⟩
    exact H.le_topologicalClosure ⟨r*y,I.mul_mem_left _ hy, map_mul f r y⟩

/-- Isometry+dense range passes to quotients by ideals. -/
lemma desc_isometry (g : (R ⧸ I) →ₐ[K] S ⧸ I.map f)
    (hg : ∀ x, g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk _ (f x))
    (isom : Isometry f) : Isometry g ∧ DenseRange g := by
  let p := Ideal.Quotient.mk I
  let q := Ideal.Quotient.mk (I.map f)
  have cont : Continuous q :=
    continuous_of_linear_of_bound (map_add q) (𝕜 := ℤ) (map_zsmul q) (C := 1)
      (fun x => (Ideal.Quotient.norm_mk_le _ _).trans (by simp))
  constructor
  · refine AddMonoidHomClass.isometry_of_norm g (fun x => le_antisymm ?_ ?_)
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨y, rfl, h⟩ := Ideal.Quotient.norm_mk_lt x hε
      rw [hg]
      exact (Ideal.Quotient.norm_mk_le _ _).trans_lt
        ((isom.norm_map_of_map_zero (map_zero _) y).trans_lt h)
    · obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hg]
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨y,hy,h⟩ := Ideal.Quotient.norm_mk_lt (q (f r)) hε
      have s : y - f r ∈ I.map f := Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub,hy]; exact sub_self _)
      suffices ‖p r‖ ≤ ‖f r + (y - f r)‖ by rw [add_sub_cancel] at this; exact this.trans_lt h
      have cl : IsClosed {z | ‖p r‖ ≤ ‖f r + z‖} := isClosed_le continuous_const (by fun_prop)
      refine closure_minimal ?_ cl
        (mapIdeal_subset f dense I s)
      rintro _ ⟨a,ha,rfl⟩
      change _ ≤ ‖f r + f a‖
      have : p r = p (r+a) := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, add_zero]
      rw [← map_add, isom.norm_map_of_map_zero (map_zero _), this]
      exact Ideal.Quotient.norm_mk_le _ _
  · intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact dense.induction_on z (isClosed_closure.preimage cont)
      (fun r => subset_closure ⟨_,hg r⟩)

include iso
lemma desc_exists :
    ∃ g : R ⧸ I →ₐ[K] S ⧸ I.map f,
      (∀ x, g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk _ (f x)) ∧
      Isometry g ∧ DenseRange g := by
  refine ⟨Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp f)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)), fun _ => rfl, ?_⟩
  exact desc_isometry f dense I _ (fun _ => rfl) iso

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {ι κ : Type} [Finite ι] [Finite κ]

variable {s : Flavor}

namespace Flavor

def rigidIncl : s.Ball ι K →ₐ[K] rigid.Ball ι K := s.incl

lemma completion (I : Ideal (s.Ball ι K)) :
    ∃ g : s.Ball ι K ⧸ I →ₐ[K] rigid.Ball ι K ⧸ I.map rigidIncl,
      (∀ x, g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk _ (rigidIncl x)) ∧
      Isometry g ∧ DenseRange g := by
  exact desc_exists (rigidIncl (s := s) (ι := ι) (K := K)) (s.isometry (ι := ι) (K := K))
    (s.incl_dense (ι := ι) (K := K)) I

instance : CompleteSpace (rigid.Ball ι K) := inferInstanceAs (CompleteSpace (T ι K 1))

instance (I : Ideal (rigid.Ball ι K)) : CompleteSpace (rigid.Ball ι K ⧸ I) :=
  QuotientAddGroup.completeSpace_left _ I.toAddSubgroup

end Flavor

section

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A]

namespace Flavor

omit [Finite ι] in
lemma eval_exists {x : ι → A} (C : ℝ) (hx : ∀ d, ‖mon x d‖ ≤ C)
    (hs : ∀ f : s.Ball ι K, Summable (fun d => T.coeff d (s.incl f) • mon x d)) :
    ∃ F : s.Ball ι K →ₐ[K] A, ∀ i, F (s.X i) = x i := by
  classical
  let L : s.Ball ι K →ₗ[K] A := {
    toFun := fun f => ∑' d, T.coeff d (s.incl f) • mon x d
    map_add' := fun f g => by
      simp only [map_add, add_smul]
      exact (hs f).tsum_add (hs g)
    map_smul' := fun c f => by
      simp only [map_smul, smul_assoc, RingHom.id_apply]
      exact ((hs f).hasSum.const_smul c).tsum_eq }
  have cont := (L.mkContinuous C (fun f =>
    (T.tsum_le (C := C) (fun d => by simpa using hx d) (g := mon x) (s.incl f)).trans
      (by rw [s.norm_incl]))).continuous
  change Continuous L at cont
  have poly (g) : L (s.poly g) = MvPolynomial.aeval x g := by
    induction g using MvPolynomial.induction_on' with
    | add _ _ h h' => rw [map_add,map_add,map_add,h,h']
    | monomial d c =>
      rw [poly, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← Algebra.smul_def,
        ← Algebra.smul_def, map_smul]
      have e : L (mon (s.X (K := K)) d) = mon x d := by
        change ∑' _, _ = _
        simp [map_mon,T.coeff_mon]
      exact congrArg (c • ·) e
  have ml (f g) : L (f*g) = L f * L g := by
    refine s.poly_dense.induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_)
    refine s.poly_dense.induction_on g (isClosed_eq (by fun_prop) (by fun_prop)) (fun b => ?_)
    rw [← map_mul, poly,poly,poly,map_mul]
  exact ⟨.ofLinearMap L (by simpa using poly 1) ml,
    fun i => (show L (s.X i) = x i by simpa using poly (MvPolynomial.X i))⟩

omit [CompleteSpace K] [Finite κ] [IsUltrametricDist A] in
/-- Block lifts. -/
lemma lift_powers (p : W κ K →ₐ[K] A)
    (lift : ∀ a : A, ∃ g, p g = a ∧ ‖g‖ ≤ ‖a‖ + 1)
    (x : A) (C : ℝ) (hx : ∀ n : ℕ, ‖x^n‖ ≤ C)
    (r : ℝ) (hr : 1 < r) :
    ∀ᶠ t : Radius in above, ∃ ht : 1 < t, ∀ n : ℕ,
      ∃ g : T κ K t, (p.comp (toW ht)) g = x^n ∧ ‖g‖ ≤ r^n * (C+2) := by
  have pc : 0 ≤ C := (norm_nonneg _).trans (hx 0)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C+2) hr
  have mp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; linarith)
  have one (n : ℕ) : ∀ᶠ t : Radius in above, ∃ ht : 1 < t,
      ∃ g : T κ K t, (p.comp (toW ht)) g = x^n ∧ ‖g‖ ≤ C+2 := by
    obtain ⟨w,e,b⟩ := lift (x^n)
    filter_upwards [W.eventually_norm w (by linarith [hx n] : ‖w‖ < C+2)] with t h
    obtain ⟨ht,g,rfl,bg⟩ := h
    exact ⟨ht,g,e,bg⟩
  filter_upwards [eventually_all.mpr (fun n : Fin m => one n.val), one m] with t h h'
  obtain ⟨ht,g,e,b⟩ := h'
  refine ⟨ht, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · obtain ⟨_,G,E,B⟩ := h ⟨_,hn⟩
      exact ⟨G,E,B.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr.le))⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    obtain ⟨G,E,B⟩ := ih k (by omega)
    refine ⟨g*G, by rw [map_mul,e,E,pow_add], ?_⟩
    rw [pow_add,mul_assoc]
    exact (norm_mul_le ..).trans (mul_le_mul (b.trans hm.le) B (norm_nonneg _) (by positivity))

omit [Finite κ] [IsUltrametricDist A] in
lemma dagger_sum (x : ι → A) (C : ι → ℝ) (hx : ∀ i, ∀ n : ℕ, ‖x i^n‖ ≤ C i)
    (p : W κ K →ₐ[K] A) (cp : Continuous p)
    (lift : ∀ a : A, ∃ g, p g = a ∧ ‖g‖ ≤ ‖a‖ + 1)
    (f : W ι K) :
    Summable (fun d => T.coeff d (W.incl f) • mon x d) := by
  let := Fintype.ofFinite ι
  obtain ⟨r,hr,F,rfl⟩ := (W.eventually_lift f).exists
  obtain ⟨t,ht,h⟩ := (gt_one.and (eventually_all.mpr
    (fun i => lift_powers p lift _ _ (hx i) _ hr))).exists
  choose _ g eg bg using h
  let G (d : ι →₀ ℕ) := ∏ i, g i (d i)
  have bound (d) : ‖G d‖ ≤ (r : ℝ)^Finsupp.degree d * ∏ i, (C i + 2) := by
    refine (Finset.norm_prod_le ..).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => bg i (d i))).trans ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [show Finsupp.degree d = ∑ i, d i from Finsupp.sum_fintype d (fun _ n => n) (by simp)]
  have sm := (T.summable bound F).map (p.comp (toW ht)) (cont_comp cp (W.continuous_toW ht))
  have eq (d) : (p.comp (toW ht)) (G d) = mon x d := by
    rw [map_prod, mon_fintype]
    exact Finset.prod_congr rfl (fun _ _ => eg _ _)
  simp only [Function.comp_def,map_smul,eq] at sm
  simp only [W.incl_toW,T.coeff_res]
  exact sm

omit [Finite κ] in
lemma eval_power (x : ι → A) (C : ι → ℝ) (hx : ∀ i, ∀ n : ℕ, ‖x i^n‖ ≤ C i)
    (p : s.Ball κ K →ₐ[K] A) (cp : Continuous p)
    (lift : ∀ a : A, ∃ g, p g = a ∧ ‖g‖ ≤ ‖a‖ + 1)
    (compl : s = rigid → CompleteSpace A) :
    ∃ F : s.Ball ι K →ₐ[K] A, ∀ i, F (s.X i) = x i := by
  classical
  let := Fintype.ofFinite ι
  have prod (d : ι →₀ ℕ) (u : Finset ι) :
      ‖∏ i ∈ u, x i^(d i)‖ ≤ u.prod C * ‖(1 : A)‖ := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i _ hn ih =>
      rw [Finset.prod_insert hn,Finset.prod_insert hn,mul_assoc]
      exact (norm_mul_le ..).trans (mul_le_mul (hx _ _) ih (norm_nonneg _)
        ((norm_nonneg _).trans (hx i 0)))
  have bound d : ‖mon x d‖ ≤ (∏ i, C i) * ‖(1:A)‖ := mon_fintype x d ▸ prod d Finset.univ
  refine eval_exists _ bound ?_
  cases s with
  | rigid =>
    have := compl rfl
    exact fun f => T.summable (C := (∏ i, C i) * ‖(1:A)‖)
      (fun d => by simpa using bound d) (rigid.incl f)
  | dagger =>
    exact dagger_sum x C hx p cp lift

end Flavor

end
open Flavor

omit [Finite ι] [CompleteSpace K] in
instance : IsUltrametricDist (s.Ball ι K) := by
  constructor
  intro x y z
  simpa only [s.isometry.dist_eq] using
    IsUltrametricDist.dist_triangle_max (s.incl x) (s.incl y) (s.incl z)

lemma quotient_ultra {R : Type} [NormedCommRing R] [IsUltrametricDist R] (I : Ideal R) :
    IsUltrametricDist (R ⧸ I) := by
  suffices h : ∀ x y : R ⧸ I, ‖x+y‖ ≤ max ‖x‖ ‖y‖ from
    ⟨fun x y z => by
      simpa [dist_eq_norm] using h (x-y) (y-z)⟩
  intro x y
  refine le_of_forall_pos_lt_add fun ε h => ?_
  obtain ⟨a,rfl,ha⟩ := Ideal.Quotient.norm_mk_lt x h
  obtain ⟨b,rfl,hb⟩ := Ideal.Quotient.norm_mk_lt y h
  rw [← map_add, ← max_add_add_right]
  exact (Ideal.Quotient.norm_mk_le ..).trans_lt
    ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt_max ha hb))

variable {A : Type} [CommRing A] [Algebra K A]
variable {Ω : Type} [NormedField Ω] [NormedAlgebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

variable [ProperSpace K]

namespace Flavor

lemma rigid_bounded (p : rigid.Ball ι K →ₐ[K] A) (hp : Function.Surjective p) (y : A)
    (hy : ∀ x : A →ₐ[K] Ω, ‖x y‖ ≤ 1) :
    ∃ C, ∀ n : ℕ, ∃ g, p g = y^n ∧ ‖g‖ ≤ C :=
  T.bounded_powers (ι := ι) (K := K) (A := A) p hp hy

lemma bounded_norm (I : Ideal (s.Ball ι K)) (y : s.Ball ι K ⧸ I)
    (hy : ∀ x : _ →ₐ[K] Ω, ‖x y‖ ≤ 1) :
    ∃ C, ∀ n : ℕ, ‖y^n‖ ≤ C := by
  obtain ⟨g,_,iso,_⟩ := completion I
  obtain ⟨C,hC⟩ := rigid_bounded (Ideal.Quotient.mkₐ K _) (Ideal.Quotient.mkₐ_surjective K _)
    (g y) (Ω := Ω) (fun x => hy (x.comp g))
  refine ⟨C, fun n => ?_⟩
  obtain ⟨a,e,b⟩ := hC n
  rw [← iso.norm_map_of_map_zero (map_zero _), map_pow,← e]
  exact (Ideal.Quotient.norm_mk_le _ _).trans b

lemma free_quotient (I : Ideal (s.Ball κ K)) (y : ι → s.Ball κ K ⧸ I)
    (hy : ∀ i (x : _ →ₐ[K] Ω), ‖x (y i)‖ ≤ 1) :
    ∃ p : s.Ball ι K →ₐ[K] s.Ball κ K ⧸ I, ∀ i, p (s.X i) = y i := by
  have := quotient_ultra I
  choose C hC using fun i => bounded_norm I _ (hy i)
  refine eval_power y C hC (Ideal.Quotient.mkₐ K I) ?_ (fun a => ?_) ?_
  · exact continuous_of_linear_of_bound (map_add _) (𝕜 := ℤ) (map_zsmul _) (C := 1)
      (fun _ => (Ideal.Quotient.norm_mk_le I _).trans (by simp))
  · obtain ⟨g,e,b⟩ := Ideal.Quotient.norm_mk_lt a zero_lt_one
    exact ⟨g,e,b.le⟩
  · rintro rfl
    infer_instance

end Flavor

lemma Aff.free (h : Aff s K A) (y : ι → A)
    (hy : ∀ i (x : A →ₐ[K] Ω), ‖x (y i)‖ ≤ 1) :
    ∃ p : s.Ball ι K →ₐ[K] A, ∀ i, p (s.X i) = y i := by
  obtain ⟨_,_,q,hq⟩ := h
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  obtain ⟨p,hp⟩ := free_quotient (RingHom.ker q) (fun i => e.symm (y i)) (Ω := Ω)
    (fun i x => hy i (x.comp e.symm.toAlgHom))
  exact ⟨e.toAlgHom.comp p,
    fun i => (congrArg e (hp i)).trans (e.apply_symm_apply _)⟩

end OAI.NumberTheory.Transcendence.TateAlgebra
