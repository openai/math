module

public import OAI.NumberTheory.Transcendence.Modularity.Def.WildSlice
import OAI.NumberTheory.Transcendence.Modularity.Def.WildExistence
import OAI.NumberTheory.Transcendence.Modularity.CNL.FFinite

/-!
# Slice: generic differential bound

At a domain quotient where a nonzero multiplier kills twisted coinvariants,
approximate absolute derivations at the fraction field point by derivations into
a large finite quotient. Differentiating matrices gives cocycles, so EP compares
the rank of derivations with 6. Choose the quotient to absorb errors from the
multiplier and from clearing denominators; we use Artin–Rees and a doubling estimate.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Def.Wild

open IsLocalRing Function Filter Matrix
open Arith Arith.Local Arith.LocalCoh LocalEP


open Module (finrank)

variable {p : Nat.Primes}

section Sample

private lemma compare {K X Y W : Type} [Field K] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup W] [Module K X] [Module K Y] [Module K W] [FiniteDimensional K Y]
    (f : X →ₗ[K] Y) (g : X →ₗ[K] W) (hg : Surjective g)
    (h : ∀ x, f x = 0 → g x = 0) :
    finrank K W ≤ finrank K Y := by
  obtain ⟨v,hv⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  apply LinearMap.finrank_le_finrank_of_injective (f := f.comp v)
  intro a b e
  have := h (v (a-b)) (by rw [map_sub, map_sub, sub_eq_zero]; exact e)
  change (g.comp v) _ = _ at this
  rwa [hv, LinearMap.id_apply, sub_eq_zero] at this

private lemma characteristic (R : CNL (k p)) : CharP R p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (k p) R) _ p.prop.ne_zero

private lemma coefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Finite) :
    ∃ (C : ℕ) (b : Fin C → S), ∀ x : S, ∃ a : Fin C → R, ∑ i, f (a i) * b i = x := by
  let := f.toAlgebra
  have : Module.Finite R S := hf
  obtain ⟨C,b,hb⟩ := Module.Finite.exists_fin (R := R) (M := S)
  refine ⟨C,b,fun x => ?_⟩
  change ∃ a : Fin C → R, ∑ i, a i • b i = x
  rw [← Submodule.mem_span_range_iff_exists_fun, hb]
  exact Submodule.mem_top

private def weight (R : CNL (k p)) (n : ℕ) : ℕ :=
  finrank (k p) (R ⧸ maximalIdeal R ^ n)

attribute [local instance] CNL.finiteQuotient

private lemma doubling (R : CNL (k p)) :
    ∃ C, ∀ n : ℕ, weight R (2*n) ≤ C * weight R n := by
  have := characteristic R
  obtain ⟨C,b,hb⟩ := coefficients _ (CNL.finite_frobenius R p)
  refine ⟨C, fun n => ?_⟩
  let mk := (Ideal.Quotient.mkₐ (k p) (maximalIdeal R ^ n)).toLinearMap
  let L : (Fin C → R) →+ R :=
    { toFun := fun a => ∑ i, frobenius R p (a i) * b i
      map_zero' := by simp
      map_add' := by simp [add_mul, Finset.sum_add_distrib] }
  let q := Ideal.Quotient.mkₐ (k p) (maximalIdeal R ^ (2*n))
  have : C * weight R n = finrank (k p) (Fin C → (R ⧸ maximalIdeal R ^ n)) := by
    simp [Module.finrank_pi_fintype, weight]
  rw [this]
  refine compare (mk.compLeft (Fin C)) (q.toLinearMap.comp (L.toZModLinearMap p))
    ((Ideal.Quotient.mk_surjective).comp hb) ?_
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change ∑ i, (a i) ^ p.val * b i ∈ _
  refine Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ ?_)
  apply Ideal.pow_le_pow_right (show 2*n ≤ n*p.val by rw [mul_comm]; gcongr; exact p.prop.two_le)
  rw [pow_mul]
  exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun ha i)) _

private lemma slow_step (R : CNL (k p)) (s : ℕ) (hs : 0 < s) :
    ∃ n : ℕ, 0 < n ∧ 10 * weight R (n+s) < 11 * weight R n := by
  obtain ⟨C,hC⟩ := doubling R
  by_contra! h
  let k₀ := 10*C+1
  have hp : 0 < k₀*s := by unfold k₀; positivity
  have hw : 0 < weight R (k₀*s) := by
    have : Nontrivial (R ⧸ maximalIdeal R ^ (k₀*s)) :=
      Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
          (Ideal.pow_le_self hp.ne'))
    exact Module.finrank_pos
  have grow (t : ℕ) : (10+t) * weight R (k₀*s) ≤ 10 * weight R (k₀*s + t*s) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul t, ← add_assoc (k₀*s)]
      nlinarith [h (k₀*s + t*s) (by omega)]
  specialize hC (k₀*s)
  rw [two_mul] at hC
  specialize grow k₀
  nlinarith [show k₀ = 10*C+1 from rfl]

private lemma ar {R : CNL (k p)} [IsDomain R] (d : R) (hd : d ≠ 0) :
    ∃ c : ℕ, 0 < c ∧ ∀ (x : R) (n : ℕ),
      d*x ∈ maximalIdeal R ^ (n+c) → x ∈ maximalIdeal R ^ n := by
  let I := maximalIdeal R
  obtain ⟨c,hc⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {d})
  simp only [smul_eq_mul, Ideal.mul_top] at hc
  refine ⟨c+1, by omega, fun x n hx => ?_⟩

  have h : d*x ∈ I ^ n * Ideal.span {d} := by
    specialize hc (n+c) (by omega)
    rw [Nat.add_sub_cancel] at hc
    apply Ideal.mul_mono le_rfl (inf_le_right (a := I ^ c))
    rw [← hc]
    exact ⟨Ideal.pow_le_pow_right (by omega) hx, Ideal.mem_span_singleton.mpr (dvd_mul_right ..)⟩
  obtain ⟨z,hz,h⟩ := Ideal.mem_mul_span_singleton.mp h
  rw [mul_comm, mul_right_inj' hd] at h
  exact h ▸ hz

lemma sample {R : CNL (k p)} [IsDomain R] (d : R) (hd : d ≠ 0) :
    ∃ (F : CNL (k p)) (q : R →ₐ[k p] F), Surjective q ∧ Finite F ∧
      10 * finrank (k p) F < 11 * finrank (k p) (LinearMap.mulLeft (k p) (q d)).range := by
  obtain ⟨s,hs,h⟩ := ar d hd
  obtain ⟨n,hn,w⟩ := slow_step R s hs
  let I := maximalIdeal R ^ (n+s)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
    (Ideal.pow_le_self (by omega))
  let q := Ideal.Quotient.mkₐ (k p) I
  have : Finite (R ⧸ I) := CNL.finiteQuotient _ _
  refine ⟨R.quotient I hI, q, Ideal.Quotient.mkₐ_surjective (k p) _, this, lt_of_lt_of_le w ?_⟩
  apply Nat.mul_le_mul_left
  refine compare ((LinearMap.mulLeft (k p) (q d)).rangeRestrict.comp q.toLinearMap)
    (Ideal.Quotient.mkₐ (k p) _).toLinearMap (Ideal.Quotient.mkₐ_surjective (k p) _) ?_
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul]
  exact congrArg Subtype.val hx

end Sample

section Relations

def pack (R : Type) [CommRing R] : (Fin 3 → R) ≃ₗ[R] sl R where
  toFun x := ⟨!![x 0,x 1;x 2,-x 0], by change trace (n := Fin 2) (R := R) _ = 0; simp⟩
  map_add' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' := by intro r x; ext i j; fin_cases i <;> fin_cases j <;> simp
  invFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  left_inv := by intro x; ext i; fin_cases i <;> rfl
  right_inv := by
    intro x
    ext i j
    fin_cases i <;> fin_cases j <;> try rfl
    change -x.val 0 0 = x.val 1 1
    simpa [neg_eq_iff_add_eq_zero, trace, Fin.sum_univ_two] using (show trace x.val = 0 from x.property)

variable {B F : CNL (k p)} {u : GR (G p) B}

def Kills (u : GR (G p) B) (d : B) : Prop :=
  ∀ x, d • x ∈ relations p (ad p u)

lemma Kills.mul {d : B} (hd : Kills u d) (a : B) : Kills u (d*a) := fun x => by
  rw [mul_smul]
  exact hd _

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra (k p) R] [Algebra (k p) S]
  (f : R →ₐ[k p] S)

def mapSl : sl R →ₗ[k p] sl S where
  toFun x := ⟨x.val.map f, by
    change trace (x.val.map f) = 0
    simpa [trace] using congrArg f (show trace x.val = 0 from x.property)⟩
  map_add' := by intros; ext; exact map_add f _ _
  map_smul' := by intros; ext; exact map_smul f _ _

lemma mapSl_pack (x : Fin 3 → R) : mapSl f (pack R x) = pack S (f ∘ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  exact map_neg f _

lemma mapSl_smul (d : R) (x) : mapSl f (d • x) = f d • mapSl f x := by
  ext
  exact map_mul f _ _

lemma mapSl_ad (v : GR (G p) R) (g) (x) :
    mapSl f (ad p v g x) = ad p (v.map f.toRingHom) g (mapSl f x) := by
  apply Subtype.ext
  change (ad p v g x).val.map f = _
  rw [ad_apply, ad_apply, Matrix.map_mul, Matrix.map_mul]
  rfl

end

lemma Kills.map {d : B} (hd : Kills u d) (f : B →ₐ[k p] F) (hf : Surjective f) :
    Kills (u.map f.toRingHom) (f d) := by
  have swap : relations p (ad p u) ≤ (relations p (ad p (u.map f.toRingHom))).comap (mapSl f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,rfl⟩
    apply Submodule.mem_comap.mpr
    exact Submodule.subset_span ⟨g,mapSl f x,by rw [map_sub, mapSl_ad, map_smul]⟩
  intro x
  obtain ⟨y,rfl⟩ := (pack F).surjective x
  choose z hz using fun i => hf (y i)
  rw [← show (⇑f ∘ z) = y from funext hz, ← mapSl_pack, ← mapSl_smul]
  exact swap (hd _)

lemma relation_bound [Finite B] {d : B} (hd : Kills u d) :
    3 * finrank (k p) (LinearMap.mulLeft (k p) d).range ≤
      finrank (k p) (relations p (ad p u)) := by
  suffices finrank (k p) (Fin 3 → (LinearMap.mulLeft (k p) d).range) ≤ _ from by
    simpa [Module.finrank_pi_fintype] using this
  let f : (Fin 3 → B) →ₗ[k p] (relations p (ad p u)) :=
    (((pack B).toLinearMap.restrictScalars (k p)).comp
        ((LinearMap.mulLeft (k p) d).compLeft (Fin 3))).codRestrict _
      (fun x => by change pack B (d • x) ∈ _; rw [map_smul]; exact hd _)
  refine compare (Y := ↥(relations p (ad p u))) f
    ((LinearMap.mulLeft (k p) d).rangeRestrict.compLeft (Fin 3)) ?_ ?_
  · intro x
    choose y hy using fun i => LinearMap.surjective_rangeRestrict _ (x i)
    exact ⟨y,funext hy⟩
  · intro x hx
    have e : d • x = 0 := (pack B).injective (by
      rw [map_zero]
      exact congrArg Subtype.val hx)
    exact funext fun i => Subtype.ext (congrFun e i)

end Relations

section Tangent

variable {A F : CNL (k p)} [Algebra A F]

lemma continuous_der [Finite F] (D : Derivation ℤ A F) : Continuous D := by
  obtain ⟨n,-,h⟩ := (CNL.isAdic A).hasBasis_nhds_zero.mem_iff.mp <|
    ((CNL.continuous (algebraMap A F)).tendsto 0) (U := {0}) (by simp)
  have h' : ∀ x ∈ maximalIdeal A ^ n, algebraMap A F x = 0 := fun _ hx => h hx
  apply continuous_of_continuousAt_zero
  apply tendsto_nhds_of_eventually_eq
  rw [map_zero]
  filter_upwards [(CNL.isAdic A).hasBasis_nhds_zero.mem_of_mem (i := n+n) trivial] with x hx
  change x ∈ maximalIdeal A ^ (n+n) at hx
  rw [pow_add] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro x hx y hy
    simp [D.leibniz, Algebra.smul_def, h' x hx, h' y hy]
  · intros; rw [map_add]; simp [*]

lemma der_trace (D : Derivation ℤ A F) (m : GL₂ A) (e : D m.det.val = 0) :
    trace (m.val.map D * (gl (algebraMap A F) m)⁻¹.val) = 0 := by
  let v := gl (algebraMap A F) m
  apply v.det.isUnit.mul_right_eq_zero.mp
  change v.val.det • trace (m.val.map D * v⁻¹.val) = 0
  have h : v.val.adjugate = v.val.det • v⁻¹.val := by
    simpa [mul_assoc] using congrArg (· * v⁻¹.val) v.val.adjugate_mul
  rw [← trace_smul, ← mul_smul_comm, ← h, adjugate_fin_two]
  rw [← e]
  change trace _ = D (m.val.det)
  simp [trace, Fin.sum_univ_two, mul_apply, det_fin_two, D.leibniz, Algebra.smul_def,
    show v.val = m.val.map (algebraMap A F) from rfl]
  ring

lemma der_mul (D : Derivation ℤ A F) (x y : M A) :
    (x*y).map D = x.map (algebraMap A F) * y.map D + x.map D * y.map (algebraMap A F) := by
  ext
  simp [mul_apply, D.leibniz, Algebra.smul_def]
  ring

lemma der_base (D : Derivation ℤ A F) (x : k p) :
    D (algebraMap _ A x) = 0 := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, D.map_intCast]

variable [Finite F] {ρ : Residual p} {u : GR (G p) A}

lemma ext_der (h : Slice ρ u) (D : Derivation ℤ A F)
    (hz : ∀ g, (u g).val.map D = 0) : D = 0 := by
  have := characteristic F
  ext x
  change D x = 0
  change x ∈ {x | D x = 0}
  refine closure_minimal ?_ (isClosed_eq (continuous_der D) continuous_const) (h.dense x)
  intro x hx
  change D x = 0
  change x ∈ Algebra.adjoin (k p) (constants A ∪ entries u) at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨-,y,rfl⟩|⟨s,rfl⟩
    · rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
    · exact congrFun (congrFun (hz s.g) s.i) s.j
  | algebraMap => exact der_base ..
  | add => rw [map_add]; simp [*]
  | mul => rw [D.leibniz]; simp [*]

lemma cocycle_embedding (h : Slice ρ u) (hc : Continuous (u.map (algebraMap A F))) :
    ∃ f : Derivation ℤ A F →ₗ[k p] Z (ad p (u.map (algebraMap A F))), Injective f := by
  let v := u.map (algebraMap A F)
  let b (D : Derivation ℤ A F) (g) : sl F :=
    ⟨(u g).val.map D * (v g)⁻¹.val, der_trace D _ (by rw [h.det]; exact der_base ..)⟩
  let l (D : Derivation ℤ A F) : Z (ad p v) := ⟨b D, by
    constructor
    · suffices Continuous (b D) from fun _ => (isOpen_discrete _).preimage this
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous fun g => (u g).val.map D * (v g)⁻¹.val
      refine Continuous.mul (continuous_matrix fun i j => ?_) ?_
      · exact (continuous_der D).comp (by have := h.cont; fun_prop)
      · change Continuous v at hc
        fun_prop
    · intro g a
      apply Subtype.ext
      simp only [Submodule.coe_add, ad_apply, b, map_mul, _root_.mul_inv_rev, Units.val_mul,
        der_mul, show ∀ g, (u g).val.map (algebraMap A F) = (v g).val from fun _ => rfl]
      simp [add_mul, mul_assoc]⟩
  let f : Derivation ℤ A F →ₗ[k p] Z (ad p v) :=
    { toFun := l
      map_add' := by
        intro D E
        apply Subtype.ext
        funext g
        apply Subtype.ext
        change ((u g).val.map D + (u g).val.map E) * _ = _
        exact add_mul ..
      map_smul' := by
        intro c D
        apply Subtype.ext
        funext g
        apply Subtype.ext
        exact smul_mul_assoc c ((u g).val.map D) _ }
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun D hD => ext_der h D fun g => ?_⟩
  have e : (u g).val.map D * (v g)⁻¹.val = 0 :=
    congrArg Subtype.val (congrFun (congrArg Subtype.val hD) g)
  simpa [mul_assoc] using congrArg (· * (v g).val) e

end Tangent

private lemma dual_lattice {R B K X : Type} [CommRing R] [CommRing B] [IsDomain B]
    [Field K] [Algebra R B] [Algebra B K] [Algebra R K] [IsScalarTower R B K]
    [IsFractionRing B K] [AddCommGroup X] [Module R X] [Module.Finite R X] :
    ∃ (ι : Type) (x : ι → X) (d : B), Finite ι ∧
      Module.rank K (X →ₗ[R] K) = Nat.card ι ∧ d ≠ 0 ∧
      ∀ y : ι → B, ∃ f : X →ₗ[R] B, ∀ i, f (x i) = d * y i := by
  classical
  obtain ⟨n,w,hw⟩ := Module.Finite.exists_fin (R := R) (M := X)
  let ev (x : X) : Module.Dual K (X →ₗ[R] K) :=
    { toFun := fun f => f x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have : Module.Finite K (X →ₗ[R] K) := by
    apply Module.Finite.of_injective (LinearMap.pi (ev ∘ w))
    intro f g h
    apply LinearMap.ext_on hw
    rintro _ ⟨j,rfl⟩
    exact congrFun h j
  obtain ⟨ι,x,hι,hd,-,surj⟩ := coordinates ev (fun _ h => LinearMap.ext h)
  choose v hv using fun i => surj (Pi.single i 1)
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B)
    (fun z : ι × Fin n => v z.1 (w z.2))
  refine ⟨ι,x,d,hι,by rw [hd, Module.finrank_eq_rank], nonZeroDivisors.ne_zero d.prop, fun y => ?_⟩
  let l := (IsScalarTower.toAlgHom R B K).toLinearMap
  let e := LinearEquiv.ofInjective l (IsFractionRing.injective B K)
  have q (i : ι) (a : X) : (d.val • v i) a ∈ l.range := by
    have : ⊤ ≤ l.range.comap (d.val • v i) := by
      rw [← hw, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact h (i,j)
    exact this (Submodule.mem_top (x := a))
  let f (i : ι) := e.symm.toLinearMap.comp ((d.val • v i).codRestrict _ (q i))
  have fval (i j) : f i (x j) = if j = i then d.val else (0 : B) := by
    apply IsFractionRing.injective B K
    calc
      _ = d.val • v i (x j) :=
        congrArg Subtype.val (e.apply_symm_apply ⟨_, q i (x j)⟩)
      _ = _ := by
        rw [show v i (x j) = (Pi.single i 1 : ι → K) j from congrFun (hv i) j]
        by_cases h : j = i <;> simp [h, Algebra.smul_def]
  let := Fintype.ofFinite ι
  exact ⟨∑ i, y i • f i, fun i => by simp [LinearMap.sum_apply, fval, mul_ite]; exact mul_comm ..⟩

open KaehlerDifferential

variable [Theory] {A B F : CNL (k p)} {ρ : Residual p} {u : GR (G p) A}

private theorem finite_test (hp : p.val ≤ 5) [Finite F] [Algebra A F] [IsScalarTower (k p) A F]
    (h : Slice ρ u) (q : Surjective (algebraMap A F))
    (d : F) (kill : Kills (u.map (algebraMap A F)) d)
    (large : 10 * finrank (k p) F < 11 * finrank (k p) (LinearMap.mulLeft (k p) d).range)
    {ι : Type} [Finite ι] (x : ι → Ω[A⁄ℤ])
    (ev : ∀ y : ι → F, ∃ l : Ω[A⁄ℤ] →ₗ[A] F, ∀ i, l (x i) = d * y i) :
    Nat.card ι ≤ 6 := by
  let v := u.map (algebraMap A F)
  have hv : Slice ρ v := h.map (IsScalarTower.toAlgHom (k p) A F) q
  have lc : IsLocallyConstant v := fun _ => (isOpen_discrete _).preimage hv.cont
  have ep := Theory.finite_ring p hp v lc ρ hv.red
  have := ep.finiteZ
  obtain ⟨f,hf⟩ := cocycle_embedding h hv.cont
  let e := (linearMapEquivDerivation ℤ A (M := F)).restrictScalars (k p)
  let V := Ω[A⁄ℤ] →ₗ[A] F
  have inj : Injective (f.comp e.toLinearMap) := hf.comp e.injective
  have : Module.Finite (k p) V := Module.Finite.of_injective _ inj
  have lower : Nat.card ι * finrank (k p) (LinearMap.mulLeft (k p) d).range ≤ finrank (k p) V := by
    let l : V →ₗ[k p] (ι → F) :=
      { toFun := fun g i => g (x i)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine le_trans ?_ l.finrank_range_le
    let inc := (LinearMap.mulLeft (k p) d).range.subtype.compLeft ι
    have hr (a) : inc a ∈ l.range := by
      choose y hy using fun i => (a i).property
      obtain ⟨g,hg⟩ := ev y
      exact ⟨g, funext fun i => (hg i).trans (hy i)⟩
    let := Fintype.ofFinite ι
    have hi : Injective (inc.codRestrict _ hr) := fun a b h =>
      funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i)
    simpa [Module.finrank_pi_fintype, Nat.card_eq_fintype_card] using
      LinearMap.finrank_le_finrank_of_injective hi
  have m := lower.trans (LinearMap.finrank_le_finrank_of_injective inj)
  rw [ep.dimZ, ep.dimH] at m
  apply arithmetic m (relation_bound kill)
    (relations p (ad p v)).finrank_quotient_add_finrank (sl_dim p (A := F)) large
where
  arithmetic {i b s q r n : ℕ} (m : i*b ≤ 2*s+q) (h : 3*b ≤ r)
      (e : q+r=s) (e' : s = 3*n) (l : 10*n < 11*b) : i ≤ 6 := by
    by_contra! hi
    have := Nat.mul_le_mul_right b (show 7 ≤ i from hi)
    omega

theorem generic_rank (hp : p.val ≤ 5) [IsDomain B] [Algebra A B] [IsScalarTower (k p) A B]
    (h : Slice ρ u) (hq : Surjective (algebraMap A B))
    (good : ∃ d : B, d ≠ 0 ∧ Kills (u.map (algebraMap A B)) d) :
    Module.rank (FractionRing B) (Derivation ℤ A (FractionRing B)) ≤ 6 := by
  have := characteristic A
  have := CNL.finite_differential A p ℤ
  obtain ⟨ι,x,c,hι,r,hc,ev⟩ :=
    dual_lattice (R := A) (X := Ω[A⁄ℤ]) (B := B) (K := FractionRing B)
  let e : (Ω[A⁄ℤ] →ₗ[A] FractionRing B) ≃ₗ[FractionRing B] Derivation ℤ A (FractionRing B) :=
    { linearMapEquivDerivation ℤ A with map_smul' := by intros; ext; rfl }
  rw [← e.rank_eq, r]
  suffices Nat.card ι ≤ 6 by exact_mod_cast this
  obtain ⟨b,hb,kill⟩ := good
  obtain ⟨F,q,hs,hF,large⟩ := sample (b*c) (mul_ne_zero hb hc)
  let qA := q.comp (IsScalarTower.toAlgHom (k p) A B)
  let := qA.toRingHom.toAlgebra
  have : IsScalarTower (k p) A F := IsScalarTower.of_algebraMap_eq fun a => (qA.commutes a).symm
  let l : B →ₐ[A] F := { q with commutes' := fun _ => rfl }
  refine finite_test hp h (hs.comp hq) (q (b*c)) ((kill.mul c).map q hs) large x ?_
  intro y
  choose z hz using fun i => hs (y i)
  obtain ⟨g,hg⟩ := ev (fun i => b * z i)
  refine ⟨l.toLinearMap.comp g, fun i => ?_⟩
  change q (g (x i)) = _
  rw [hg, ← mul_assoc, mul_comm c b, map_mul, hz]

end OAI.NumberTheory.Transcendence.Modularity.Def.Wild
