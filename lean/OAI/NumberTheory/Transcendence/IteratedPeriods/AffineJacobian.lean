module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Jacobian neighborhoods in affine coordinates

For a formally smooth algebra in any finite generating coordinates, the
complex zero locus is locally cut out by equations whose Jacobian can be
completed to an invertible matrix. Formal smoothness gives a retraction
modulo the square of the relation ideal, which identifies the possible
first-order limits of the rescaled polynomial equations.
-/

noncomputable section
open Set Filter Topology Function MvPolynomial

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

variable {K : Type*} [Field K] [Algebra K ℂ] {ι : Type*} [Fintype ι]
  {A : Type*} [CommRing A] [Algebra K A] {a : ι → A}

private abbrev Poly (K ι : Type*) [Field K] := MvPolynomial ι K
private def evaluate (p : Poly K ι) (y : ι → ℂ) : ℂ := aeval y p

private def relationIdeal (K : Type*) [Field K] [Algebra K A] (a : ι → A) :=
  RingHom.ker (aeval (R := K) a)

-- Lift the identity through the quotient by the square of the relation ideal.
omit [Algebra K ℂ] [Fintype ι] in
private lemma exists_polynomial_lift [Algebra.FormallySmooth K A]
    (surj : Surjective (aeval (R := K) a)) :
    ∃ r : ι → Poly K ι, (∀ i, aeval a (r i) = a i) ∧
      ∀ p ∈ relationIdeal K a, aeval r p ∈ relationIdeal K a ^ 2 := by
  let f := aeval (R := K) a
  let I := relationIdeal K a ^ 2
  obtain ⟨s, hs⟩ := (Algebra.FormallySmooth.iff_split_surjection f surj).mp
    (show Algebra.FormallySmooth K A from inferInstance)
  choose r e using fun i => Ideal.Quotient.mk_surjective (s (a i))
  refine ⟨r, fun i => (congrArg f.kerSquareLift (e i)).trans ?_, fun p hp => ?_⟩
  · exact AlgHom.congr_fun hs (a i)
  have ec : (Ideal.Quotient.mkₐ K I).comp (aeval r) = s.comp f := by
    ext i
    change (Ideal.Quotient.mkₐ K I) (aeval r (X i)) = s (aeval a (X i))
    rw [aeval_X, aeval_X]
    exact e i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (AlgHom.congr_fun ec p).trans (show s (f p) = 0 by rw [show f p = 0 from hp, map_zero])

private lemma differentiableAt_evaluate (p : Poly K ι) (x : ι → ℂ) :
    DifferentiableAt ℂ (evaluate p) x := by
  unfold evaluate
  induction p using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact differentiableAt_const _
  | add _ _ ha hb => simp only [map_add]; exact ha.add hb
  | mul_X _ _ ha =>
    simp only [map_mul, aeval_X]
    exact ha.mul (differentiableAt_apply _ _)

private lemma tendsto_rescaled_sub_evaluate {y z : ℕ → ι → ℂ} {x v : ι → ℂ}
    (hy : Tendsto y atTop (𝓝 x)) (hz : Tendsto z atTop (𝓝 x)) {c : ℕ → ℂ}
    (hv : ∀ i, Tendsto (fun n => c n * (y n i - z n i)) atTop (𝓝 (v i))) (p : Poly K ι) :
    Tendsto (fun n => c n * (evaluate p (y n) - evaluate p (z n))) atTop
      (𝓝 (fderiv ℂ (evaluate p) x v)) := by
  induction p using MvPolynomial.induction_on with
  | C => unfold evaluate; simp
  | add p q hp hq =>
    rw [show evaluate (p+q) = evaluate p + evaluate q from funext fun _ => map_add ..,
      fderiv_add (differentiableAt_evaluate ..) (differentiableAt_evaluate ..), add_apply]
    refine (hp.add hq).congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.add_apply]; ring
  | mul_X p i hp =>
    let L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have e : evaluate (p * X i) = evaluate p * ⇑L :=
      funext fun u => by simp [evaluate, L]
    rw [e, fderiv_mul (differentiableAt_evaluate ..) L.differentiableAt, L.fderiv]
    change Tendsto _ _ (𝓝 (evaluate p x * v i + x i * _))
    have h₁ : Tendsto (evaluate p ∘ y) atTop (𝓝 (evaluate p x)) := (differentiableAt_evaluate p x).continuousAt.tendsto.comp hy
    refine ((h₁.mul (hv i)).add ((tendsto_pi_nhds.mp hz i).mul hp)).congr' ?_
    filter_upwards with n
    simp [L]; ring

private def algebraicZeroSet (I : Ideal (Poly K ι)) : Set (ι → ℂ) :=
  {x | ∀ p ∈ I, evaluate p x = 0}

private lemma exists_rescaling_subseq {I : Ideal (Poly K ι)} {y : ℕ → ι → ℂ} {x : ι → ℂ}
    (hy : Tendsto y atTop (𝓝 x)) (h : ∀ n, y n ∉ algebraicZeroSet I) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (c : ℕ → ℂ),
      (∀ p ∈ I, ∃ z, Tendsto (fun n => c n * evaluate p (y (φ n))) atTop (𝓝 z)) ∧
      (∃ p ∈ I, ¬Tendsto (fun n => c n * evaluate p (y (φ n))) atTop (𝓝 0)) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let z (n : ℕ) (p : s) := evaluate p.val (y n)
  have nz (n) : z n ≠ 0 := by
    intro hz
    apply h n
    have sub : I ≤ RingHom.ker (aeval (y n)) := by
      rw [← hs, Submodule.span_le]
      exact fun p hp => congrFun hz ⟨p, hp⟩
    exact fun _ hp => sub hp
  let c (n : ℕ) := (‖z n‖ : ℂ)⁻¹
  have un (n) : c n • z n ∈ Metric.sphere 0 1 := by
    simp [norm_smul, c, nz]
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq un
  refine ⟨φ,hφ,c ∘ φ,?_,?_⟩
  · intro p hp
    rw [← hs] at hp
    induction hp using Submodule.span_induction with
    | mem p hp => exact ⟨_, tendsto_pi_nhds.mp hlim ⟨p, hp⟩⟩
    | zero => exact ⟨0, by simp [evaluate]⟩
    | add p q _ _ ih jh =>
      exact ⟨_, by simpa [evaluate, mul_add] using ih.choose_spec.add jh.choose_spec⟩
    | smul p q _ ih =>
      have t := ((differentiableAt_evaluate p x).continuousAt.tendsto.comp hy).comp hφ.tendsto_atTop
      exact ⟨_, by simpa [evaluate, mul_left_comm, Function.comp_def] using t.mul ih.choose_spec⟩
  · by_contra! hall
    have : u = 0 := funext fun p => tendsto_nhds_unique (tendsto_pi_nhds.mp hlim p)
      (hall _ (hs ▸ Submodule.subset_span p.property))
    simp [this] at hu

private lemma exists_fderiv_eq_of_rescaled [Algebra.FormallySmooth K A]
    (surj : Surjective (aeval (R := K) a)) {x : ι → ℂ} (hx : x ∈ algebraicZeroSet (relationIdeal K a))
    {y : ℕ → ι → ℂ} (hy : Tendsto y atTop (𝓝 x))
    {c : ℕ → ℂ} (h : ∀ p ∈ relationIdeal K a,
      ∃ z, Tendsto (fun n => c n * evaluate p (y n)) atTop (𝓝 z)) :
    ∃ v, ∀ p ∈ relationIdeal K a, Tendsto (fun n => c n * evaluate p (y n)) atTop
                            (𝓝 (fderiv ℂ (evaluate p) x v)) := by
  obtain ⟨r, hr, hr2⟩ := exists_polynomial_lift surj
  have co (i) : X i - r i ∈ relationIdeal K a := by
    change aeval a _ = 0
    rw [map_sub, aeval_X, hr, sub_self]
  let z n i := evaluate (r i) (y n)
  have hz : Tendsto z atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i => by
    have e : x i = evaluate (r i) x := by
      simpa [evaluate, sub_eq_zero] using hx _ (co i)
    rw [e]
    exact (differentiableAt_evaluate _ _).continuousAt.tendsto.comp hy
  choose v hv using fun i => h _ (co i)
  have hv' (i) : Tendsto (fun n => c n * (y n i - z n i)) atTop (𝓝 (v i)) := by
    simpa [evaluate, z] using hv i
  refine ⟨v, fun p hp => ?_⟩
  have zero (q) (hq : q ∈ relationIdeal K a ^ 2) :
      Tendsto (fun n => c n * evaluate q (y n)) atTop (𝓝 0) := by
    rw [pow_two] at hq
    refine Submodule.smul_induction_on (I := relationIdeal K a) (N := relationIdeal K a)
      (p := fun q => Tendsto (fun n => c n * evaluate q (y n)) atTop (𝓝 0)) hq ?_ ?_
    · intro q hq b hb
      have t := (h _ hq).choose_spec.mul ((differentiableAt_evaluate b x).continuousAt.tendsto.comp hy)
      rw [hx _ hb, mul_zero] at t
      simpa [evaluate, mul_assoc] using t
    · intro q b iq ib
      simpa [evaluate, mul_add] using iq.add ib
  have t : Tendsto (fun n => c n * evaluate p (z n)) atTop (𝓝 0) := by
    refine (zero _ (hr2 _ hp)).congr (fun n => ?_)
    exact congrArg _ (AlgHom.congr_fun (comp_aeval r (aeval (y n))) p)
  simpa [mul_sub] using (tendsto_rescaled_sub_evaluate hy hz hv' p).add t

private lemma exists_jacobian_coordinates (I : Ideal (Poly K ι)) (x : ι → ℂ) :
    ∃ (S : Set ι) (p : ι → Poly K ι),
      (∀ i ∈ S, p i ∈ I) ∧
      Bijective (fderiv ℂ (fun y i => evaluate (p i) y) x) ∧
      ∀ v : ι → ℂ, (∀ i ∈ S, fderiv ℂ (evaluate (p i)) x v = 0) →
        ∀ q ∈ I, fderiv ℂ (evaluate q) x v = 0 := by
  classical
  let d (p : Poly K ι) := (fderiv ℂ (evaluate p) x).toLinearMap
  let D (p : ι → Poly K ι) := LinearMap.pi fun i => d (p i)
  let H (S : Set ι) := ∃ p : ι → Poly K ι, (∀ i ∈ S, p i ∈ I) ∧ Injective (D p)
  have h0 : H ∅ := by
    have e v i : D X v i = v i := by
      change fderiv ℂ (evaluate ((X i) : Poly K ι)) x v = _
      unfold evaluate; simp only [aeval_X]
      let L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      change fderiv ℂ L x v = _
      rw [L.fderiv]
      rfl
    exact ⟨X, by simp, fun v w h => funext fun i => by rw [← e v, ← e w, h]⟩
  obtain ⟨S, ⟨p, hp, hD⟩,max⟩ := (Set.toFinite {S | H S}).exists_maximal ⟨∅,h0⟩
  have sur : Surjective (D p) := LinearMap.injective_iff_surjective.mp hD
  refine ⟨S, p, hp,?_,fun v hv q hq => ?_⟩
  · rw [fderiv_pi (fun i => differentiableAt_evaluate (p i) x)]
    exact (show Bijective (D p) from ⟨hD, sur⟩)
  choose w hw using fun i => sur (Pi.single i 1)
  have annihilate (i) (hi : i ∉ S) : d q (w i) = 0 := by
    by_contra hn
    have h : H (insert i S) := by
      let r := update p i q
      refine ⟨r, ?_, (injective_iff_map_eq_zero (D r)).mpr ?_⟩
      · rintro j (rfl | hj)
        · simpa [r]
        · have : j ≠ i := fun e => hi (e ▸ hj)
          simpa [r, this] using hp j hj
      · intro z hz
        have e (j) : d (r j) z = 0 := congrFun hz j
        let c := D p z i
        have cz : c • w i = z := by
          apply hD
          rw [map_smul, hw]
          funext j
          by_cases h : j = i
          · simp [h, c]
          · have ez : D p z j = 0 := show d (p j) z = 0 by simpa [r, h] using e j
            simp [h, ez]
        have eq : c * d q (w i) = 0 := by
          rw [← smul_eq_mul, ← map_smul, cz]
          simpa [r] using e i
        rw [← cz, (mul_eq_zero.mp eq).resolve_right hn, zero_smul]
    exact hi ((max h (subset_insert ..)) (mem_insert _ _))
  have e : v = ∑ i, (D p v i) • w i := by
    apply hD; ext j
    simp [map_sum, hw, Pi.single_apply]
  change d q v = 0
  rw [e, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · rw [show D p v i = 0 from hv i hi, zero_smul, map_zero]
  · rw [map_smul, annihilate i hi, smul_zero]

@[expose] public def coordinatePoints (K : Type*) [Field K] [Algebra K ℂ] [Algebra K A]
    (a : ι → A) : Set (ι → ℂ) :=
  range (fun pt : A →ₐ[K] ℂ => pt ∘ a)

omit [Fintype ι] in
public theorem mem_coordinatePoints_iff (surj : Surjective (aeval (R := K) a)) {x : ι → ℂ} :
    x ∈ coordinatePoints K a ↔ ∀ p : MvPolynomial ι K, aeval a p = 0 → aeval x p = 0 := by
  constructor
  · rintro ⟨pt, rfl⟩ p hp
    change aeval (pt ∘ a) p = _
    rw [Function.comp_def, ← comp_aeval a pt, AlgHom.comp_apply, hp, map_zero]
  · intro h
    refine ⟨(aeval a).liftOfSurjective surj (aeval x) h, ?_⟩
    funext i
    simpa using AlgHom.congr_fun ((aeval a).liftOfSurjective_comp surj (aeval x) h) (X i)

/-- Jacobian patches from algebra smoothness, in any generating coordinates. -/
public theorem exists_jacobian_patch [Algebra.FormallySmooth K A]
    (surj : Surjective (aeval (R := K) a)) {x : ι → ℂ} (hx : x ∈ coordinatePoints K a) :
    ∃ (S : Set ι) (p : ι → MvPolynomial ι K),
      (∀ i ∈ S, aeval a (p i) = 0) ∧
      Bijective (fderiv ℂ (fun y i => aeval y (p i)) x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ coordinatePoints K a ↔ ∀ i ∈ S, aeval y (p i) = 0 := by
  obtain ⟨S, p, hp, hb, hv⟩ := exists_jacobian_coordinates (relationIdeal K a) x
  have iff y : y ∈ coordinatePoints K a ↔ y ∈ algebraicZeroSet (relationIdeal K a) := mem_coordinatePoints_iff surj
  refine ⟨S, p, hp, hb,?_⟩
  suffices h : ∀ᶠ y in 𝓝 x, (∀ i ∈ S, evaluate (p i) y = 0) → y ∈ algebraicZeroSet (relationIdeal K a) by
    filter_upwards [h] with y hy
    exact (iff y).trans ⟨fun hy i hi => hy _ (hp _ hi), hy⟩
  by_contra! f
  obtain ⟨y, hy, hbad⟩ := frequently_iff_seq_forall.mp f
  obtain ⟨φ,hφ,c, hc, q, hq, hne⟩ := exists_rescaling_subseq hy fun n => (hbad n).2
  obtain ⟨v, hlim⟩ := exists_fderiv_eq_of_rescaled surj ((iff x).mp hx) (hy.comp hφ.tendsto_atTop) hc
  have z (i) (hi : i ∈ S) : fderiv ℂ (evaluate (p i)) x v = 0 := by
    refine tendsto_nhds_unique (hlim _ (hp i hi)) (tendsto_const_nhds.congr fun n => ?_)
    simp [(hbad _).1 i hi]
  exact hne ((hv v z q hq) ▸ hlim q hq)

end OAI.NumberTheory.Transcendence.IteratedPeriods
