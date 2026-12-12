module

public import OAI.NumberTheory.Transcendence.TateAlgebra.DaggerPoints
public import OAI.NumberTheory.Transcendence.TateAlgebra.Laurent

/-!
# Scalar functions on good algebras

For the dagger geometry below we need only the smooth setting.
Here is the corresponding piece of affinoid theory for
quotients of W satisfying our mild formal lifting condition.
K is complete algebraically closed; we use ordinary K-points.

**Good algebras** in this file are these quotients, i.e. quotients of
a Washnitzer algebra (finitely many variables) satisfying `Lifts`.

* `Good.detect`: equality is detected on K-points.
* `Laurent.represents`: gluing scalar functions given by series
  on the two sides of a Laurent cutoff follows from the algebraic
  gluing lemma, using detection (and that `Lifts` persists).
* `Good.free`: W maps to good algebras given bounded coordinate images.
  Add one such coordinate to a presentation: any new W-function
  is already represented in the old algebra by gluing at the
  coordinate in question scaled down very slightly (so one side
  of the split is empty).
* `Good.local_to_global`: a scalar function on K-points
  is represented by an element of A if it is represented locally
  for a finite rational cover (test condition `Tests`).
  For example, this allows local constructions using extraction
  of values over good algebras (provided it agrees on K-points).
  Again from Laurent gluing. The finite refinement part is
  a tournament-style argument picking the max among a finite list
  of products (see `Cell.pin_to_cell`), refining at each step by
  the Laurent split, always keeping the current max a unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

universe u

section Algebra

variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]

def IdealLifts (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] (I : Ideal A) :
    Prop :=
  ∀ {C : Type u} [CommRing C] [Algebra k C] (ε : C →ₐ[k] k), IsNilpotent (RingHom.ker ε) →
    ∀ {B : Type u} [CommRing B] [Algebra k B] (p : B →ₐ[k] C), Function.Surjective p →
      IsNilpotent (RingHom.ker p) → ∀ f : A →ₐ[k] C, I ≤ RingHom.ker f →
        ∃ g : A →ₐ[k] B, p.comp g = f ∧ I ≤ RingHom.ker g

lemma factors (q : A →ₐ[k] B) (hq : Function.Surjective q) (f : A →ₐ[k] C)
    (h : RingHom.ker q ≤ RingHom.ker f) :
    ∃ g : B →ₐ[k] C, g.comp q = f :=
  ⟨_,q.liftOfSurjective_comp hq f h⟩

lemma ker_le_comp (q : A →ₐ[k] B) (p : B →ₐ[k] C) :
    RingHom.ker q ≤ RingHom.ker (p.comp q) := by
  intro x h; rw [RingHom.mem_ker, AlgHom.comp_apply, RingHom.mem_ker.mp h, map_zero]

lemma idealLifts_iff (q : A →ₐ[k] B) (hq : Function.Surjective q) :
    IdealLifts k (RingHom.ker q) ↔ Lifts k B := by
  constructor
  · intro h _ _ _ ε hε _ _ _ p hp hn f
    obtain ⟨g,hg,hk⟩ := h ε hε p hp hn _ (ker_le_comp q f)
    obtain ⟨g',rfl⟩ := factors q hq g hk
    exact ⟨g', (AlgHom.cancel_right hq).mp hg⟩
  · intro h _ _ _ ε hε _ _ _ p hp hn f hf
    obtain ⟨f',rfl⟩ := factors q hq f hf
    obtain ⟨g,rfl⟩ := h ε hε p hp hn f'
    exact ⟨_, rfl, ker_le_comp q g⟩

lemma assemble (det : ∀ a b : A, (∀ x : A →ₐ[k] k, x a = x b) → a = b)
    (v : (A →ₐ[k] k) → B →ₐ[k] k)
    (h : ∀ b : B, ∃ a : A, ∀ x : A →ₐ[k] k, x a = v x b) :
    ∃ f : B →ₐ[k] A, ∀ x : A →ₐ[k] k, x.comp f = v x := by
  choose f hf using h
  refine ⟨{ toFun := f
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ }, fun x => AlgHom.ext fun b => hf b x⟩
  all_goals intros; apply det; intro x; simp [hf]

lemma nil_of_mem {I : Ideal A} (hn : IsNilpotent I) {x : A} (hx : x ∈ I) :
    IsNilpotent x := by
  obtain ⟨n,hn⟩ := hn
  exact ⟨n, Ideal.mem_bot.mp (hn.le (Ideal.pow_mem_pow hx _))⟩

lemma nil_ker_comp {p : A →ₐ[k] B} {q : B →ₐ[k] C}
    (hp : IsNilpotent (RingHom.ker p)) (hq : IsNilpotent (RingHom.ker q)) :
    IsNilpotent (RingHom.ker (q.comp p)) := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  refine ⟨m*n, ?_⟩
  rw [pow_mul]
  refine bot_unique ((Ideal.pow_right_mono ?_ n).trans hn.le)
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  refine bot_unique ((Ideal.pow_right_mono ?_ m).trans hm.le)
  exact Ideal.map_le_iff_le_comap.mpr (fun _ => id)

lemma lift_inv (p : A →ₐ[k] B) (hp : Function.Surjective p)
    (hn : IsNilpotent (RingHom.ker p)) {x : A} {y : B} (he : p x * y = 1) :
    ∃ z, p z = y ∧ x * z = 1 := by
  obtain ⟨a,rfl⟩ := hp y
  have h : IsNilpotent (1 - x*a) := nil_of_mem hn (by simp [he])
  have hu : IsUnit x :=
    isUnit_of_mul_isUnit_left (y := a) (by simpa using h.isUnit_one_sub)
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨z, (hu.map p).mul_left_cancel (by rw [← map_mul, hz, map_one, he]), hz⟩

lemma ker_mk (I : Ideal A) : RingHom.ker (Ideal.Quotient.mkₐ k I) = I :=
  Ideal.Quotient.mkₐ_ker k I

lemma idealLifts_iff_quot (I : Ideal A) :
    IdealLifts k I ↔ Lifts k (A ⧸ I) := by
  rw [← idealLifts_iff (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective _ _), ker_mk]

lemma RationalMax.exists_of_ne_top (h : RationalMax k A) {I : Ideal A} (hI : I ≠ ⊤) :
    ∃ x : A →ₐ[k] k, I ≤ RingHom.ker x := by
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨x,rfl⟩ := h m hm
  exact ⟨x,hle⟩

lemma RationalMax.isUnit (h : RationalMax k A) {a : A}
    (ha : ∀ x : A →ₐ[k] k, x a ≠ 0) : IsUnit a := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨x,hx⟩ := h.exists_of_ne_top hn
  exact ha x (hx (Ideal.subset_span (Set.mem_singleton a)))

def Represents (F : (A →ₐ[k] k) → k) : Prop :=
  ∃ a : A, ∀ x : A →ₐ[k] k, x a = F x

end Algebra

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

structure Good (K A : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing A] [Algebra K A] : Prop where
  presentation : ∃ (ι : Type u) (_ : Finite ι) (p : W ι K →ₐ[K] A), Function.Surjective p
  lifts : Lifts K A

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

variable {ι : Type u} [Finite ι]

lemma IdealLifts.good {I : Ideal (W ι K)} (h : IdealLifts K I) :
    Good K (W ι K ⧸ I) :=
  ⟨⟨ι, inferInstance, _, Ideal.Quotient.mkₐ_surjective _ _⟩, (idealLifts_iff_quot _).mp h⟩

variable [CompleteSpace K]

lemma Good.noetherian (h : Good K A) : IsNoetherianRing A := by
  obtain ⟨_,_,p,hp⟩ := h.presentation
  exact isNoetherianRing_of_surjective _ _ p.toRingHom hp

lemma Good.jacobson (h : Good K A) : IsJacobsonRing A := by
  obtain ⟨_,_,p,hp⟩ := h.presentation
  exact isJacobsonRing_of_surjective ⟨p.toRingHom,hp⟩

section

variable [IsAlgClosed K]

lemma Good.rationalMax (h : Good K A) : RationalMax K A := by
  obtain ⟨_,_,p,hp⟩ := h.presentation
  exact W.rationalMax p hp

lemma Good.reduced (h : Good K A) : IsReduced A := by
  have := h.noetherian
  exact Lifts.reduced h.lifts h.rationalMax

lemma Good.detect (h : Good K A) {x y : A} (he : ∀ a : A →ₐ[K] K, a x = a y) : x = y := by
  have := h.jacobson
  have := h.reduced
  exact h.rationalMax.detect he

lemma IdealLifts.detect {I : Ideal (W ι K)} (h : IdealLifts K I)
    {f : W ι K} (hf : ∀ x : W ι K →ₐ[K] K, I ≤ RingHom.ker x → x f = 0) : f ∈ I := by
  let p := Ideal.Quotient.mkₐ K I
  refine Ideal.Quotient.eq_zero_iff_mem.mp (show p f = 0 from ?_)
  refine h.good.detect (fun x => ?_)
  rw [map_zero]
  exact hf (x.comp p) ((ker_mk _).ge.trans (ker_le_comp p x))

end

/-! ## Nilpotent tests -/

namespace W

omit [Finite ι] in
lemma norm_X_apply_le (x : W ι K →ₐ[K] K) (i : ι) : ‖x (X i)‖ ≤ 1 :=
  (norm_apply_le x _).trans (norm_X _).le

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma near (ε : A →ₐ[K] K) (hn : IsNilpotent (RingHom.ker ε))
    {x : A} (hx : ‖ε x‖ ≤ 1) : Near K x := by
  refine ⟨_,hx,?_⟩
  exact nil_of_mem hn (by simp [RingHom.mem_ker])

lemma augmented_ext (ε : A →ₐ[K] K) (hn : IsNilpotent (RingHom.ker ε))
    (f g : W ι K →ₐ[K] A) :
    (∀ i, f (X i) = g (X i)) → f = g :=
  hom_ext f g (fun i => near ε hn (norm_X_apply_le (ε.comp f) i))

lemma extend (ε : A →ₐ[K] K) (hn : IsNilpotent (RingHom.ker ε))
    (x : W ι K →ₐ[K] A) {t : A} (ht : ‖ε t‖ ≤ 1) :
    ∃ g : W (Option ι) K →ₐ[K] A, g.comp (rename some) = x ∧ g (X none) = t := by
  have he : ∀ i : Option ι, Near K (i.elim t (fun i => x (X i))) := by
    rintro (_|i)
    · exact near ε hn ht
    · exact near ε hn (norm_X_apply_le (ε.comp x) i)
  refine ⟨realize he, augmented_ext ε hn _ _ ?_, realize_X ..⟩
  simp

lemma scalar_extend (x : W ι K →ₐ[K] K) {t : K} (ht : ‖t‖ ≤ 1) :
    ∃ g : W (Option ι) K →ₐ[K] K, g.comp (rename some) = x ∧ g (X none) = t :=
  extend (.id K K) (by simp [RingHom.ker_eq_bot_iff_eq_zero]) x ht

lemma lift_extend (ε : C →ₐ[K] K) (he : IsNilpotent (RingHom.ker ε))
    (p : B →ₐ[K] C) (hn : IsNilpotent (RingHom.ker p))
    (f : W (Option ι) K →ₐ[K] C)
    (g : W ι K →ₐ[K] B) (hg : p.comp g = f.comp (rename some))
    (t : B) (ht : p t = f (X none)) :
    ∃ h : W (Option ι) K →ₐ[K] B,
      p.comp h = f ∧ h.comp (rename some) = g ∧ h (X none) = t := by
  have bnd : ‖(ε.comp p) t‖ ≤ 1 := by
    rw [AlgHom.comp_apply, ht]
    exact norm_X_apply_le (ε.comp f) _
  obtain ⟨h,rfl,rfl⟩ := extend (ε.comp p) (nil_ker_comp hn he) g bnd
  refine ⟨h, augmented_ext ε he _ _ ?_,rfl,rfl⟩
  rintro (_|i)
  · exact ht
  · simpa only [AlgHom.comp_apply, rename_X] using DFunLike.congr_fun hg (X i)

end W

namespace Laurent

open W

variable {I : Ideal (W ι K)} {f : W ι K}

lemma plus_ker (p : W (Option ι) K →ₐ[K] A) :
    plusIdeal I f ≤ RingHom.ker p ↔
    I ≤ RingHom.ker (p.comp (rename some)) ∧ p (X none) = (p.comp (rename some)) f := by
  rw [plus_le_iff, RingHom.mem_ker, map_sub, sub_eq_zero]; rfl

lemma minus_ker (p : W (Option ι) K →ₐ[K] A) :
    minusIdeal I f ≤ RingHom.ker p ↔
    I ≤ RingHom.ker (p.comp (rename some)) ∧ (p.comp (rename some)) f * p (X none) = 1 := by
  rw [minus_le_iff, RingHom.mem_ker, map_sub, map_mul, map_one, sub_eq_zero]; rfl

lemma plus_lifts (hi : IdealLifts K I) (f : W ι K) :
    IdealLifts K (plusIdeal I f) := by
  intro _ _ _ ε he _ _ _ p hp hn x hx
  obtain ⟨hk,ht⟩ := (plus_ker _).mp hx
  obtain ⟨g,hg,hk'⟩ := hi ε he p hp hn _ hk
  obtain ⟨h,hh,he',ht'⟩ := lift_extend ε he p hn x g hg (g f)
    ((DFunLike.congr_fun hg f).trans ht.symm)
  refine ⟨h,hh,?_⟩
  rw [plus_ker, he']
  exact ⟨hk',ht'⟩

lemma minus_lifts (hi : IdealLifts K I) (f : W ι K) :
    IdealLifts K (minusIdeal I f) := by
  intro _ _ _ ε he _ _ _ p hp hn x hx
  obtain ⟨hk,ht⟩ := (minus_ker _).mp hx
  obtain ⟨g,hg,hk'⟩ := hi ε he p hp hn _ hk
  rw [← hg, AlgHom.comp_apply] at ht
  obtain ⟨t,hpt,ht'⟩ := lift_inv p hp hn ht
  obtain ⟨h,hh,he',ht''⟩ := lift_extend ε he p hn x g hg t hpt
  refine ⟨h,hh,?_⟩
  rw [minus_ker, he', ht'']
  exact ⟨hk',ht'⟩

variable [IsAlgClosed K]

private lemma both_mem (hi : IdealLifts K I) {F G : W (Option ι) K}
    (h : ∀ (x : W ι K →ₐ[K] K) (u v : W (Option ι) K →ₐ[K] K),
      I ≤ RingHom.ker x →
      u.comp (rename some) = x → v.comp (rename some) = x →
      u (X none) = x f → x f * v (X none) = 1 → u F = v G) :
    plus F - minus G ∈ bothIdeal I f := by
  apply both_iterated_le
  refine IdealLifts.detect (plus_lifts (minus_lifts hi _) _) (fun p hp => ?_)
  obtain ⟨hk,ht⟩ := (plus_ker _).mp hp
  change _ ≤ RingHom.ker (p.comp minus) at hk
  obtain ⟨hk',ht'⟩ := (minus_ker _).mp hk
  rw [map_sub, sub_eq_zero]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine h _ _ _ hk' ?_ rfl ?_ ht'
  · refine AlgHom.ext fun a => ?_
    simp only [AlgHom.comp_apply, plus_rename, minus_rename]
  · rw [AlgHom.comp_apply, plus_X]
    exact ht

/-- Scalar gluing via series on Laurent halves. -/
lemma represents (hl : Lifts K A) (p : W ι K →ₐ[K] A) (hp : Function.Surjective p)
    (f : W ι K) {s : (A →ₐ[K] K) → K} (F G : W (Option ι) K)
    (hF : ∀ (x : A →ₐ[K] K) (u : W (Option ι) K →ₐ[K] K),
      u.comp (rename some) = x.comp p → u (X none) = x (p f) → u F = s x)
    (hG : ∀ (x : A →ₐ[K] K) (u : W (Option ι) K →ₐ[K] K),
      u.comp (rename some) = x.comp p → x (p f) * u (X none) = 1 → u G = s x) :
    Represents s := by
  have hm : plus F - minus G ∈ bothIdeal (RingHom.ker p) f := by
    refine both_mem ((idealLifts_iff p hp).mpr hl) (fun x u v hx hu hv eu ev => ?_)
    obtain ⟨a,rfl⟩ := factors p hp x hx
    exact (hF a u hu eu).trans (hG a v hv ev).symm
  obtain ⟨H,h1,h2⟩ := glue hm
  refine ⟨p H, fun x => ?_⟩
  rcases le_total ‖x (p f)‖ 1 with le|ge
  · obtain ⟨u,hu,eu⟩ := scalar_extend (x.comp p) le
    have hk : plusIdeal (RingHom.ker p) f ≤ RingHom.ker u := by
      rw [plus_ker, hu]
      exact ⟨ker_le_comp ..,eu⟩
    have e := hk h1
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← AlgHom.comp_apply, hu, hF x u hu eu] at e
    exact e.symm
  · have lt : ‖(x (p f))⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ge
    obtain ⟨u,hu,eu⟩ := scalar_extend (x.comp p) lt
    have ev : x (p f) * u (X none) = 1 := by
      rw [eu, mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le ge))]
    have hk : minusIdeal (RingHom.ker p) f ≤ RingHom.ker u := by
      rw [minus_ker, hu]
      exact ⟨ker_le_comp ..,ev⟩
    have e := hk h2
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← AlgHom.comp_apply, hu, hG x u hu ev] at e
    exact e.symm

end Laurent

/-! ## Presentation extension by bounded elements -/

variable [IsAlgClosed K]
open W

def Bounded (K : Type u) [NontriviallyNormedField K] {A : Type u}
    [CommRing A] [Algebra K A] (a : A) : Prop :=
  ∀ x : A →ₐ[K] K, ‖x a‖ ≤ 1

namespace W

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma norm_gt_one {r : ℝ} (hr : 1 < r) : ∃ b : K, 1 < ‖b‖ ∧ ‖b‖ < r := by
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm K 1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ hr
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact hx.not_gt hn)
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x pos
  refine ⟨b, ?_, ?_⟩
  · exact lt_of_not_ge (fun le => hx.not_ge (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) le))
  · exact lt_of_not_ge (fun le =>
      hn.not_ge (by rw [norm_pow]; exact pow_le_pow_left₀ (zero_le_one.trans hr.le) le _))

lemma rescale (F : W (Option ι) K) :
    ∃ (b : K), 1 < ‖b‖ ∧ ∃ G : W (Option ι) K,
      ∀ u v : W (Option ι) K →ₐ[K] K,
        u.comp (rename some) = v.comp (rename some) →
        b * u (X none) = v (X none) → u G = v F := by
  obtain ⟨r,hr,f,rfl⟩ := (eventually_lift F).exists
  obtain ⟨b,hb,hb'⟩ := norm_gt_one (K := K) hr
  obtain ⟨s,hs,hs',hle⟩ : ∃ s : Radius, 1 < s ∧ s ≤ r ∧ ‖b‖*(s : ℝ) ≤ r :=
    (gt_one.and ((eventually_le hr).and
      ((tendsto_const_nhds.mul tendsto_coe).eventually (ge_mem_nhds (by simpa))))).exists
  let x (i : Option ι) : T (Option ι) K s :=
    i.elim (b • T.X none) (fun i => T.X (some i))
  have hx (i) : ‖x i‖ ≤ (r : ℝ) := by
    cases i with
    | none => simpa [x, norm_smul]
    | some => simpa [x]
  refine ⟨b,hb,toW hs (T.eval hx f),fun u v e e' => ?_⟩
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply v]
  apply T.map_unique
  · exact cont_comp (cont_comp (continuous_apply u) (continuous_toW _)) (T.continuous_eval hx)
  · exact cont_comp (continuous_apply v) (continuous_toW _)
  · intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, T.eval_X, toW_X]
    cases i with
    | none =>
      change u (toW hs (b • T.X none)) = _
      rwa [map_smul, toW_X, map_smul, smul_eq_mul]
    | some i => simpa [x] using DFunLike.congr_fun e (X i)

end W

lemma Good.extend (h : Good K A) (p : W ι K →ₐ[K] A) (hp : Function.Surjective p)
    {a : A} (ha : Bounded K a) :
    ∃ q : W (Option ι) K →ₐ[K] A, q.comp (rename some) = p ∧ q (X none) = a := by
  choose v hv hx using fun x => scalar_extend (x.comp p) (ha x)
  suffices ∀ F, Represents (fun x => v x F) by
    obtain ⟨q,hq⟩ := assemble (fun _ _ => h.detect) v this
    refine ⟨q, AlgHom.ext fun f => h.detect (fun x => ?_), h.detect (fun x => ?_)⟩
    · rw [AlgHom.comp_apply, ← AlgHom.comp_apply, hq, ← AlgHom.comp_apply, hv, AlgHom.comp_apply]
    · rw [← AlgHom.comp_apply, hq, hx]
  intro F
  obtain ⟨b,hb,G,hG⟩ := rescale F
  obtain ⟨f,hf⟩ := hp (b⁻¹ • a)
  have ne := norm_pos_iff.mp (zero_lt_one.trans hb)
  refine Laurent.represents h.lifts p hp f G 0 (fun x u hu he => ?_) (fun x u _ he => ?_)
  · exact hG _ _ (hu.trans (hv x).symm) (by rw [he,hf,map_smul,smul_eq_mul,mul_inv_cancel_left₀ ne,hx])
  · rw [hf, map_smul, smul_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul₀ ne, mul_one] at he
    exact False.elim (hb.not_ge <| by
      rw [← he, norm_mul]
      exact (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)).trans
        ((one_mul _).trans_le (norm_X_apply_le u _)))

lemma Good.coordinates (h : Good K A) (s : Finset A) (hs : ∀ a ∈ s, Bounded K a) :
    ∃ (κ : Type u) (_ : Finite κ) (p : W κ K →ₐ[K] A),
      Function.Surjective p ∧ ∀ a ∈ s, ∃ i, p (X i) = a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨κ,hκ,p,hp⟩ := h.presentation
    exact ⟨κ,hκ,p,hp,by simp⟩
  | @insert a s _ ih =>
    simp only [Finset.forall_mem_insert] at hs
    obtain ⟨κ,hκ,p,hp,hi⟩ := ih hs.2
    obtain ⟨q,rfl,hq⟩ := h.extend p hp hs.1
    refine ⟨Option κ, inferInstance, q, ?_, ?_⟩
    · intro x; obtain ⟨f,hf⟩ := hp x; exact ⟨_,hf⟩
    · rw [Finset.forall_mem_insert]
      refine ⟨⟨none,hq⟩, fun x hx => ?_⟩
      obtain ⟨i,hi⟩ := hi x hx
      exact ⟨some i, by simpa using hi⟩

omit [Finite ι] in
lemma Good.ext_X (h : Good K A) {p q : W ι K →ₐ[K] A}
    (he : ∀ i, p (X i) = q (X i)) : p = q := by
  refine AlgHom.ext fun f => h.detect (fun x => ?_)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  apply map_unique
  · exact continuous_apply _
  · exact continuous_apply _
  · simp [he]

/-- Mapping property of W to good algebras.  -/
lemma Good.free (h : Good K A) {x : ι → A} (hx : ∀ i, Bounded K (x i)) :
    ∃! p : W ι K →ₐ[K] A, ∀ i, p (X i) = x i := by
  have hr := Set.finite_range x
  obtain ⟨κ,hκ,p,-,hi⟩ := h.coordinates hr.toFinset (by simpa)
  choose e he using fun i => hi (x i) (hr.mem_toFinset.mpr (Set.mem_range_self i))
  have hq : ∀ i, (p.comp (rename e)) (X i) = x i := by simpa
  exact ⟨_, hq, fun _ h' => h.ext_X (fun i => (h' i).trans (hq i).symm)⟩

/-! ## Locality -/

/-- Representation on all good test objects mapping scalars into S. -/
def Tests (F : (A →ₐ[K] K) → K) (S : Set (A →ₐ[K] K)) : Prop :=
  ∀ {B : Type u} [CommRing B] [Algebra K B], Good K B → ∀ q : A →ₐ[K] B,
    (∀ x : B →ₐ[K] K, x.comp q ∈ S) →
    Represents (fun x => F (x.comp q))

namespace Tests

variable {F : (A →ₐ[K] K) → K} {S : Set (A →ₐ[K] K)}

open Laurent

omit [CompleteSpace K] [IsAlgClosed K] in
private lemma step (p : B →ₐ[K] A) (hp : Function.Surjective p)
    (r : B →ₐ[K] C) (I : Ideal C) (hi : Good K (C ⧸ I))
    (hker : RingHom.ker p ≤ I.comap r)
    (hle : ∀ (x : A →ₐ[K] K) (u : C →ₐ[K] K),
      u.comp r = x.comp p → I ≤ RingHom.ker u → x ∈ S)
    (h : Tests F S) :
    ∃ G, ∀ (x : A →ₐ[K] K) (u : C →ₐ[K] K),
      u.comp r = x.comp p → I ≤ RingHom.ker u → u G = F x := by
  let m := Ideal.Quotient.mkₐ K I
  have hm : RingHom.ker m = I := ker_mk I
  obtain ⟨q,hq⟩ := factors p hp (m.comp r) (fun _ hz => hm.ge (hker hz))
  have compat (x : _ →ₐ[K] K) :
      (x.comp m).comp r = (x.comp q).comp p := by
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hq]
  obtain ⟨z,hz⟩ := h hi q (fun x => hle _ _ (compat x)
    (hm.ge.trans (ker_le_comp m x)))
  have surj : Function.Surjective m := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨G,rfl⟩ := surj z
  refine ⟨G,fun x u hu hk => ?_⟩
  obtain ⟨y,rfl⟩ := factors m surj u (hm.le.trans hk)
  rw [← (AlgHom.cancel_right hp).mp ((compat y).symm.trans hu)]
  exact hz y

omit [IsAlgClosed K] in
private lemma stepW (p : W ι K →ₐ[K] A) (hp : Function.Surjective p)
    (I : Ideal (W (Option ι) K)) (hi : IdealLifts K I)
    (hker : RingHom.ker p ≤ I.comap (rename some))
    (hle : ∀ (x : A →ₐ[K] K) (u : W (Option ι) K →ₐ[K] K),
      u.comp (rename some) = x.comp p → I ≤ RingHom.ker u → x ∈ S)
    (h : Tests F S) :
    ∃ G, ∀ (x : A →ₐ[K] K) (u : W (Option ι) K →ₐ[K] K),
      u.comp (rename some) = x.comp p → I ≤ RingHom.ker u → u G = F x :=
  step p hp (rename some) I (IdealLifts.good hi) hker hle h

lemma cut (h : Good K A) (a : A)
    (hP : Tests F {x | ‖x a‖ ≤ 1}) (hN : Tests F {x | 1 ≤ ‖x a‖}) :
    Represents F := by
  obtain ⟨ι,_,p,hp⟩ := h.presentation
  obtain ⟨f,rfl⟩ := hp a
  have hi : IdealLifts K (RingHom.ker p) := (idealLifts_iff p hp).mpr h.lifts
  obtain ⟨G,hG⟩ := stepW p hp _ (plus_lifts hi f)
    ((plus_le_iff _).mp le_rfl).1 (fun x u hu hk => by
      rw [plus_ker, hu, AlgHom.comp_apply] at hk
      change ‖x (p f)‖ ≤ 1
      rw [← hk.2]; exact norm_X_apply_le _ _) hP
  obtain ⟨H,hH⟩ := stepW p hp _ (minus_lifts hi f)
    ((minus_le_iff _).mp le_rfl).1 (fun x u hu hk => by
      rw [minus_ker, hu, AlgHom.comp_apply] at hk
      change 1 ≤ ‖x (p f)‖
      calc
        _ = ‖x (p f)‖ * ‖u (X none)‖ := by rw [← norm_mul, hk.2, norm_one]
        _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (norm_X_apply_le _ _)) hN
  refine Laurent.represents h.lifts p hp f G H ?_ ?_
  · intro x u hu he
    refine hG x u hu ?_
    rw [plus_ker, hu]
    exact ⟨ker_le_comp .., he⟩
  · intro x u hu he
    refine hH x u hu ?_
    rw [minus_ker, hu]
    exact ⟨ker_le_comp .., he⟩

lemma compare (a b : A) (hb : ∀ x ∈ S, x b ≠ 0)
    (h₁ : Tests F {x ∈ S | ‖x a‖ ≤ ‖x b‖})
    (h₂ : Tests F {x ∈ S | ‖x b‖ ≤ ‖x a‖}) :
    Tests F S := by
  intro B _ _ hB q hq
  have unit : IsUnit (q b) := hB.rationalMax.isUnit (fun x => hb _ (hq x))
  obtain ⟨c,hc⟩ : q b ∣ q a := unit.dvd
  have rule (x : B →ₐ[K] K) :
      ‖(x.comp q) a‖ = ‖(x.comp q) b‖ * ‖x c‖ := by simp [hc]
  apply cut hB c
  · intro C _ _ hC p hp
    refine h₁ hC (p.comp q) (fun y => ⟨hq (y.comp p),?_⟩)
    rw [← AlgHom.comp_assoc, rule]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp y)
  · intro C _ _ hC p hp
    refine h₂ hC (p.comp q) (fun y => ⟨hq (y.comp p),?_⟩)
    rw [← AlgHom.comp_assoc, rule]
    exact le_mul_of_one_le_right (norm_nonneg _) (hp y)

omit [CompleteSpace K] [IsAlgClosed K] in
lemma mono {S' : Set (A →ₐ[K] K)} (h : Tests F S) (hle : S' ⊆ S) : Tests F S' :=
  fun hB q hq => h hB q (fun x => hle (hq x))

lemma refine_max (b : A) (hb : ∀ x ∈ S, x b ≠ 0) (t : Finset A)
    (h : ¬ Tests F S) :
    ∃ c, (c = b ∨ c ∈ t) ∧ ∃ U ⊆ S, ¬ Tests F U ∧
      ∀ x ∈ U, ‖x b‖ ≤ ‖x c‖ ∧ ∀ a ∈ t, ‖x a‖ ≤ ‖x c‖ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨b,.inl rfl,S,le_rfl,h,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨c,hc,U,hu,bad,hm⟩ := ih
    have ne (x) (hx : x ∈ U) : x c ≠ 0 :=
      norm_pos_iff.mp ((norm_pos_iff.mpr (hb x (hu hx))).trans_le (hm x hx).1)
    rcases not_and_or.mp (fun ⟨h₁,h₂⟩ => bad (compare a c ne h₁ h₂)) with h'|h'
    · refine ⟨c,hc.imp_right (Finset.mem_insert_of_mem),_,fun _ hx => hu hx.1,h',?_⟩
      rintro x ⟨hx,hle⟩
      obtain ⟨hxb,hxt⟩ := hm x hx
      rw [Finset.forall_mem_insert]
      exact ⟨hxb,hle,hxt⟩
    · refine ⟨a,.inr (Finset.mem_insert_self ..),_,fun _ hx => hu hx.1,h',?_⟩
      rintro x ⟨hx,hle⟩
      obtain ⟨hxb,hxt⟩ := hm x hx
      rw [Finset.forall_mem_insert]
      exact ⟨hxb.trans hle,le_rfl, fun d hd => (hxt d hd).trans hle⟩

lemma finite_max (t : Finset A) (ht : ∀ x ∈ S, ∃ a ∈ t, 1 ≤ ‖x a‖)
    (h : ∀ c ∈ t, Tests F {x ∈ S | ∀ a ∈ t, ‖x a‖ ≤ ‖x c‖}) :
    Tests F S := by
  by_contra bad
  obtain ⟨b,hb,hb'⟩ := NormedField.exists_norm_lt K zero_lt_one
  obtain ⟨c,hc,U,hu,bad,hm⟩ := refine_max (algebraMap K A b)
    (fun x _ => by simpa using norm_pos_iff.mp hb) t bad
  apply bad
  rcases hc with rfl|hc
  · intro B _ _ _ q hq
    refine ⟨0, fun x => ?_⟩
    obtain ⟨a,ha,ge⟩ := ht _ (hu (hq x))
    exact False.elim (hb'.not_ge (by simpa using ge.trans ((hm _ (hq x)).2 a ha)))
  · exact mono (h c hc) (fun x hx => ⟨hu hx,(hm x hx).2⟩)

omit [CompleteSpace K] [IsAlgClosed K] in
lemma global (h : Tests F Set.univ) (hA : Good K A) : Represents F :=
  h hA (.id K A) (fun _ => trivial)

end Tests

/-! ## Finite rational cells -/

/-- Condition v(den) ≥ max(1, v(nums)). -/
@[ext] structure Cell (R : Type*) where
  den : R
  nums : Finset R

namespace Cell

variable {R S : Type*}

def Contains (c : Cell R) (v : R → ℝ) : Prop :=
  1 ≤ v c.den ∧ ∀ a ∈ c.nums, v a ≤ v c.den

open scoped Classical

def map (f : R → S) (c : Cell R) : Cell S :=
  ⟨f c.den, c.nums.image f⟩

lemma contains_map (f : R → S) (c : Cell R) (v : S → ℝ) :
    (c.map f).Contains v ↔ c.Contains (fun a => v (f a)) := by
  simp [map, Contains]

variable [CommMonoid R]

def all (c : Cell R) : Finset R := insert 1 (insert c.den c.nums)

lemma contains_iff_all (c : Cell R) (v : R → ℝ) (h : v 1 = 1) :
    c.Contains v ↔ ∀ a ∈ c.all, v a ≤ v c.den := by
  simp [Contains, all, h]

variable {D : Type*} [Fintype D] (c : D → Cell R)

def grid : Finset R :=
  ((Fintype.piFinset (fun i => (c i).all)).image (fun x => ∏ i, x i))

def pins : Finset R :=
  (((Fintype.piFinset (fun i => (c i).all)).filter
    (fun x => ∃ i, x i = (c i).den)).image (fun x => ∏ i, x i))

lemma mem_grid {a : R} :
    a ∈ grid c ↔ ∃ x : D → R, (∀ i, x i ∈ (c i).all) ∧ (∏ i, x i) = a := by
  simp [grid]

lemma mem_pins {a : R} :
    a ∈ pins c ↔ ∃ x : D → R, (∀ i, x i ∈ (c i).all) ∧
      (∃ i, x i = (c i).den) ∧ (∏ i, x i) = a := by
  simp [pins, and_assoc]

lemma pins_subset_grid : pins c ⊆ grid c := by
  intro a ha
  obtain ⟨x,hx,-,rfl⟩ := (mem_pins c).mp ha
  exact (mem_grid c).mpr ⟨x,hx,rfl⟩

lemma one_grid : (1 : R) ∈ grid c :=
  (mem_grid c).mpr ⟨fun _ => 1, by simp [all]⟩

lemma cover (v : R →* ℝ) (hv : ∀ a, 0 ≤ v a) (h : ∃ i, (c i).Contains v) :
    ∃ p ∈ pins c, ∀ a ∈ grid c, v a ≤ v p := by
  obtain ⟨i,hi⟩ := h
  have ex (j : D) : ∃ a ∈ (c j).all, (∀ b ∈ (c j).all, v b ≤ v a) ∧ (j = i → a = (c j).den) := by
    by_cases h : j = i
    · subst j
      exact ⟨_, by simp [all], (contains_iff_all _ _ v.map_one).mp hi, fun _ => rfl⟩
    · obtain ⟨a,ha,e⟩ := (c j).all.exists_max_image v ⟨1, by simp [all]⟩
      exact ⟨a,ha,e, by simp [h]⟩
  choose x hx he hxi using ex
  refine ⟨_,(mem_pins c).mpr ⟨x,hx,⟨i,hxi i rfl⟩,rfl⟩,fun a ha => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (mem_grid c).mp ha
  rw [map_prod, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => hv _) (fun j _ => he j _ (hy j))

lemma pin_to_cell {p : R} (hp : p ∈ pins c) :
    ∃ i, ∀ v : R →* ℝ, (∀ a, 0 ≤ v a) → (∀ a ∈ grid c, v a ≤ v p) → (c i).Contains v := by
  obtain ⟨x,hx,⟨i,hi⟩,rfl⟩ := (mem_pins c).mp hp
  refine ⟨i,fun v hv h => (contains_iff_all _ _ v.map_one).mpr fun b hb => ?_⟩
  have py (bj : R) : v (∏ j, Function.update x i bj j) =
      v bj * ∏ j ∈ Finset.univ.erase i, v (x j) := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  have px : v (∏ j, x j) = v (c i).den * ∏ j ∈ Finset.univ.erase i, v (x j) := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
  have pos := h 1 (one_grid c)
  rw [map_one, px] at pos
  refine le_of_mul_le_mul_right ?_ (pos_of_mul_pos_right (zero_lt_one.trans_le pos) (hv _))
  rw [← px, ← py]
  refine h _ ((mem_grid c).mpr ⟨_, ?_, rfl⟩)
  intro j
  by_cases e : j = i
  · subst j; simpa
  · simpa [e] using hx j

end Cell

lemma Tests.rational {F : (A →ₐ[K] K) → K} {S : Set (A →ₐ[K] K)}
    {D : Type*} [Finite D] (c : D → Cell A)
    (hc : ∀ x ∈ S, ∃ i, (c i).Contains (fun a => ‖x a‖))
    (h : ∀ i, Tests F {x ∈ S | (c i).Contains (fun a => ‖x a‖)}) :
    Tests F S := by
  let := Fintype.ofFinite D
  let v (x : A →ₐ[K] K) : A →* ℝ :=
    { toFun := fun a => ‖x a‖
      map_one' := by simp
      map_mul' := by simp }
  have cov (x) (hx : x ∈ S) := Cell.cover c (v x) (fun a => norm_nonneg (x a)) (hc x hx)
  apply Tests.finite_max (Cell.pins c)
  · intro x hx
    obtain ⟨p,hp,he⟩ := cov x hx
    exact ⟨p,hp,((v x).map_one.ge.trans (he 1 (Cell.one_grid c)))⟩
  · intro p hp
    obtain ⟨i,hi⟩ := Cell.pin_to_cell c hp
    refine Tests.mono (h i) (fun x hx => ⟨hx.1, hi (v x) (fun a => norm_nonneg (x a)) ?_⟩)
    obtain ⟨q,hq,he⟩ := cov x hx.1
    exact fun a ha => (he a ha).trans (hx.2 _ hq)

/-- Locality of representation under a finite rational cover. The
hypothesis for a cell is stated as a test on good algebras that
send all scalar points into that cell. -/
lemma Good.local_to_global (hA : Good K A) {F : (A →ₐ[K] K) → K}
    {D : Type*} [Finite D] (c : D → Cell A)
    (hc : ∀ x : A →ₐ[K] K, ∃ i, (c i).Contains (fun a => ‖x a‖))
    (h : ∀ i, Tests F {x | (c i).Contains (fun a => ‖x a‖)}) :
    Represents F :=
  Tests.global (Tests.rational c (fun x _ => hc x)
    (fun i => Tests.mono (h i) (fun _ hx => hx.2))) hA

end OAI.NumberTheory.Transcendence.TateAlgebra
