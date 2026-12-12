module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Order.Filter.FilterProduct

/-! # Definable points

A nonempty semialgebraic set has a point definable over its coefficient
field. Such points have algebraic coordinates, and conversely. They are
dense.

We also record a consequence of QE along vertical lines: uniformly
finitely many frontier points, and polynomial equations.
-/

public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

open Set Filter Topology

variable {k : Set ℝ} {X Y : Type*} [SACoord X] [SACoord Y]
variable {R S : Type*} [CommRing R] [CommRing S]

section Tests

variable {ι : Type*} {e : R →+* ℝ} {p : (ι → ℝ) → Prop}

/-- Truth depends only on finitely many polynomial sign tests. -/
lemma QF.tests (hp : QF e p) :
    ∃ s : Finset (MvPolynomial ι R), ∀ x y,
      (∀ f ∈ s, (0 < f.eval₂ e x ↔ 0 < f.eval₂ e y)) → (p x ↔ p y) := by
  classical
  induction hp with
  | pos f => exact ⟨{f},fun _ _ h => h f (Finset.mem_singleton_self _)⟩
  | and _ _ ih ij =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ij
    exact ⟨s ∪ t, fun _ _ h => and_congr
      (hs _ _ fun f hf => h f (Finset.mem_union_left _ hf))
      (ht _ _ fun f hf => h f (Finset.mem_union_right _ hf))⟩
  | not _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s, fun _ _ h => (hs _ _ h).not⟩

/-- Restrict to a polynomial curve. Finitely many tests suffice: if not
locally constant at t then some nonzero test polynomial vanishes there.
The statement holds uniformly in parameters (specializations S → ℝ). -/
lemma QF.curve (hp : QF e p) (φ : R →+* S) (b : ι → Polynomial S) :
    ∃ tests : Finset (Polynomial S), ∀ g : S →+* ℝ, (∀ r, g (φ r) = e r) →
      ∀ t : ℝ,
        (∀ᶠ y in 𝓝 t, p (fun i => (b i).eval₂ g t) ↔ p (fun i => (b i).eval₂ g y)) ∨
        (∃ f ∈ tests, f.map g ≠ 0 ∧ f.eval₂ g t = 0) := by
  classical
  obtain ⟨s,hs⟩ := hp.tests
  let P := MvPolynomial.eval₂Hom (Polynomial.C.comp φ) b
  refine ⟨s.image P, fun g hg t => ?_⟩
  rw [or_iff_not_imp_right]
  intro h
  have localSign (f) (hf : f ∈ s) :
      ∀ᶠ y in 𝓝 t, (0 < ((P f).map g).eval t ↔ 0 < ((P f).map g).eval y) := by
    by_cases hz : (P f).map g = 0
    · simp [hz]
    have hne : ((P f).map g).eval t ≠ 0 := by
      rw [Polynomial.eval_map]
      exact fun ht => h ⟨_, Finset.mem_image_of_mem _ hf, hz, ht⟩
    have hc := (((P f).map g).continuous.continuousAt (x := t))
    rcases hne.lt_or_gt with h|h
    · exact (hc.eventually (gt_mem_nhds h)).mono fun _ hy => iff_of_false h.not_gt (not_lt.mpr hy.le)
    · exact (hc.eventually (lt_mem_nhds h)).mono fun _ hy => iff_of_true h hy
  have eq (x : ℝ) (f) :
      ((P f).map g).eval x = f.eval₂ e (fun i => (b i).eval₂ g x) := by
    rw [Polynomial.eval_map]
    have : (Polynomial.eval₂RingHom g x).comp P =
        MvPolynomial.eval₂Hom e (fun i => (b i).eval₂ g x) := by
      ext <;> simp [P, hg]
    exact DFunLike.congr_fun this _
  filter_upwards [(eventually_all_finset s).mpr localSign] with y hy
  exact hs _ _ (by simpa only [eq] using hy)

end Tests

section One

variable [QE] {p : ℝ → Prop}

/-- In one variable, locally constant except for finitely many roots. -/
lemma local_iff_or_root (hp : SA k p)
    (e : R →+* ℝ) (he : ∀ x ∈ k, x ∈ e.range) :
    ∃ s : Finset (Polynomial R), ∀ x,
      (∀ᶠ y in 𝓝 x, p x ↔ p y) ∨
        (∃ f ∈ s, f.map e ≠ 0 ∧ f.eval₂ e x = 0) := by
  have h : SA k (fun x : Unit → ℝ => p (x ())) := by sadef
  obtain ⟨s,hs⟩ := (h.qf_of_mem he).curve (.id R) (fun _ => Polynomial.X)
  exact ⟨s, by simpa using hs e (fun _ => rfl)⟩

lemma frontier_finite {s : Set ℝ} (hs : SA k (fun x => x ∈ s)) : (frontier s).Finite := by
  obtain ⟨t,ht⟩ := hs.local_iff_or_root (.id ℝ) (fun x _ => ⟨x,rfl⟩)
  have h : (⋃ f ∈ ((t : Set (Polynomial ℝ)) \ {0}), {x | f.IsRoot x}).Finite :=
    t.finite_toSet.sdiff.biUnion fun _ h => Polynomial.finite_setOfPred_isRoot h.2
  rw [frontier_eq_closure_inter_closure]
  refine h.subset ?_
  rintro x ⟨hx,hx'⟩
  rcases ht x with hl|⟨f,hf,hne,hx⟩
  · obtain ⟨_,h1,h2⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hl).exists
    obtain ⟨_,h3,h4⟩ := ((mem_closure_iff_frequently.mp hx').and_eventually hl).exists
    exact (h3 (h4.mp (h2.mpr h1))).elim
  · exact mem_iUnion₂.mpr ⟨f,⟨hf, by simpa using hne⟩, hx⟩

lemma finite_or_interior {s : Set ℝ} (hs : SA k (fun x => x ∈ s)) :
    s.Finite ∨ (interior s).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  exact or_iff_not_imp_right.mpr fun h =>
    hs.frontier_finite.subset fun _ hx =>
      ⟨subset_closure hx, by rw [not_not.mp h]; simp⟩

end One

/-- Every neighborhood contains a definable open neighborhood. -/
lemma exists_open [TopologicalSpace X] (k : Set ℝ) [SASpace k X]
    {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ t, x ∈ t ∧ t ⊆ s ∧ IsOpen t ∧ SA k (fun y => y ∈ t) := by
  obtain ⟨n,f,hf,ef⟩ := SASpace.exists_embedding k X
  rw [ef.nhds_eq_comap] at hs
  obtain ⟨u,hu,hus⟩ := hs
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (half_pos hr)
  have hd : DenseRange (fun p : Fin n → ℚ => fun i => (p i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨p,hp⟩ := hd.exists_dist_lt (f x) hq
  refine ⟨f ⁻¹' Metric.ball (fun i => ↑(p i)) q, hp, ?_,
    Metric.isOpen_ball.preimage ef.continuous, by sadef⟩
  have h : (q : ℝ) + dist (fun i => ↑(p i)) (f x) ≤ r := by
    rw [dist_comm]; linarith
  exact (preimage_mono ((Metric.ball_subset_ball' h).trans hr')).trans hus

lemma const_iff [SAObject k X] {x : X} :
    Const k x ↔ SA k (fun y => x = y) :=
  ⟨fun _ => by sadef, fun _ => graph_iff.mpr (by sadef)⟩

lemma const_image {x : X} {f : X → Y} (hf : SA k f) (hx : Const k x) :
    Const k (f x) :=
  hf.comp hx

/-- A definable set finite as a whole consists of definable points. -/
lemma const_of_finite [SAObject k X] {s : Set X}
    (hs : SA k (fun x => x ∈ s)) (hfin : s.Finite) {x} (hx : x ∈ s) :
    Const k x := by
  obtain ⟨n,t,e,_,he,_⟩ := SAObject.exists_equiv (k := k) (X := X)
  let f := fun z => (e z).val
  have hv := (((hfin.image f).sdiff (t := {f x})).isClosed.isOpen_compl.mem_nhds
    (x := f x) (by simp))
  obtain ⟨u,hx',hu,_,h⟩ := exists_open k hv
  rw [const_iff]
  refine (hs.and (h.comp he.val)).congr' fun y => ?_
  refine ⟨fun ⟨hy,hy'⟩ => ?_, by rintro rfl; exact ⟨hx,hx'⟩⟩
  symm
  apply e.injective
  apply Subtype.ext
  exact of_not_not fun hn => hu hy' ⟨mem_image_of_mem f hy, hn⟩

section Points

variable [QE]

lemma real_point {s : Set ℝ} (hs : SA k (fun x => x ∈ s))
    (hne : s.Nonempty) : ∃ x ∈ s, Const k x := by
  rcases hs.finite_or_interior with h|h
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,hs.const_of_finite h hx⟩
  · obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior h
    exact ⟨_,interior_subset hq,ratCast q⟩

lemma tuple_point {n : ℕ} {p : (Fin n → ℝ) → Prop} (hp : SA k p)
    (hne : ∃ x, p x) : ∃ x, p x ∧ Const k x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,pi (fun i => i.elim0)⟩
  | succ n ih =>
    have he : {t | ∃ y, p (Fin.cons t y)}.Nonempty := by
      obtain ⟨x,hx⟩ := hne
      exact ⟨x 0,Fin.tail x, by rwa [Fin.cons_self_tail]⟩
    obtain ⟨t,ht,ht'⟩ := real_point (k := k) (by sadef) he
    obtain ⟨y,hy,hy'⟩ := ih (p := fun y => p (Fin.cons t y)) (by sadef) ht
    exact ⟨_,hy,fin_cons ht' hy'⟩

lemma nonempty_const (k : Set ℝ) (X : Type*) [SACoord X] [SAObject k X] [Nonempty X] :
    ∃ x : X, Const k x := by
  obtain ⟨n,t,e,ht,_,he⟩ := SAObject.exists_equiv (k := k) (X := X)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,hy,hy'⟩ := ht.tuple_point ⟨_,(e x).property⟩
  exact ⟨e.symm ⟨y,hy⟩, by sadef⟩

/-- A nonempty definable set has a definable point. -/
lemma point [SAObject k X] {p : X → Prop} (hp : SA k p)
    (hne : ∃ x, p x) : ∃ x, p x ∧ Const k x := by
  let := SAObject.subtype hp
  have : Nonempty (Subtype p) := by obtain ⟨_,h⟩ := hne; exact ⟨⟨_,h⟩⟩
  obtain ⟨x,hx⟩ := nonempty_const k (Subtype p)
  exact ⟨x,x.property,hx.val⟩

lemma dense_const (k : Set ℝ) (X : Type*) [SACoord X] [TopologicalSpace X] [SASpace k X] :
    Dense {x : X | Const k x} := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨t,hx',ht,_,ht'⟩ := exists_open k (hs.mem_nhds hx)
  obtain ⟨y,hy,hy'⟩ := ht'.point ⟨_,hx'⟩
  exact ⟨_,ht hy,hy'⟩

end Points

lemma const_of_algebraic {K : Type*} [Field K] [SACoord K] [SAObject k K]
    [SAAdd k K] [SAMul k K] [Algebra R K]
    (hi : Function.Injective (algebraMap R K))
    (hc : ∀ r, Const k (algebraMap R K r)) {x : K} (hx : IsAlgebraic R x) :
    Const k x := by
  obtain ⟨p,hp,hx⟩ := hx
  let s := {y | Polynomial.aeval y p = (0:K)}
  have hs : SA k (fun y => y ∈ s) :=
    (SA.aeval p self (fun _ => hc _)).eq zero
  have hne := (Polynomial.map_injective _ hi).ne hp
  rw [Polynomial.map_zero] at hne
  apply hs.const_of_finite _ hx
  exact (Polynomial.finite_setOfPred_isRoot hne).subset fun y hy => (Polynomial.eval_map ..).trans hy

lemma real_algebraic [QE] (R : Type*) [CommRing R] [Algebra R ℝ] {x : ℝ} (hx : Const k x)
    (he : ∀ r ∈ k, r ∈ (algebraMap R ℝ).range) : IsAlgebraic R x := by
  obtain ⟨s,h⟩ := (const_iff.mp hx).local_iff_or_root _ he
  rcases h x with h|⟨f,_,hf,hx⟩
  · obtain ⟨y,hy,hy'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))).and
      self_mem_nhdsWithin).exists
    exact (hy' (hy.mp rfl).symm).elim
  · exact ⟨f, fun e => hf (by rw [e, Polynomial.map_zero]), hx⟩

lemma const_real_iff [QE] {x : ℝ} :
    Const k x ↔ IsAlgebraic (Subring.closure k) x :=
  ⟨fun h => real_algebraic _ h (fun r hr => ⟨⟨r, Subring.subset_closure hr⟩,rfl⟩),
    const_of_algebraic (Subring.subtype_injective _) (fun r => const_closure r.property)⟩

lemma real_alg {x : ℝ} (h : IsAlgebraic ℚ x) : Const k x :=
  const_of_algebraic (algebraMap ℚ ℝ).injective ratCast h

lemma complex_alg {x : ℂ} (h : IsAlgebraic ℚ x) : Const k x :=
  const_of_algebraic (algebraMap ℚ ℂ).injective ratCast h

lemma const_real_empty_iff [QE] {x : ℝ} :
    Const ∅ x ↔ IsAlgebraic ℚ x :=
  ⟨fun h => real_algebraic _ h (fun _ he => he.elim), real_alg⟩

lemma const_complex_empty_iff [QE] {x : ℂ} :
    Const ∅ x ↔ IsAlgebraic ℚ x := by
  refine ⟨fun h => ?_, complex_alg⟩
  have hi : IsAlgebraic ℚ Complex.I :=
    .of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  rw [← Complex.re_add_im x]
  exact ((const_real_empty_iff.mp h.re).algebraMap (A := ℂ)).add
    (((const_real_empty_iff.mp h.im).algebraMap (A := ℂ)).mul hi)


@[sadef const 950] lemma real_subfield (K : IntermediateField ℚ ℝ)
    [Algebra.IsAlgebraic ℚ K] (x : K) : SA k (fun _ : X => x) :=
  subtype_iff.mpr <| const <| real_alg <|
    IntermediateField.isAlgebraic_iff.mp (show IsAlgebraic ℚ x from Algebra.IsAlgebraic.isAlgebraic x)

@[sadef const 950] lemma complex_subfield (K : IntermediateField ℚ ℂ)
    [Algebra.IsAlgebraic ℚ K] (x : K) : SA k (fun _ : X => x) :=
  subtype_iff.mpr <| const <| complex_alg <|
    IntermediateField.isAlgebraic_iff.mp (show IsAlgebraic ℚ x from Algebra.IsAlgebraic.isAlgebraic x)

@[sadef 1250] lemma real_closure (x : algebraicClosure ℚ ℝ) :
    SA k (fun _ : X => (x : ℝ)) :=
  const <| real_alg (mem_algebraicClosure_iff.mp x.property)

/-- In particular the predicate definition agrees with the usual choice of
coefficients for periods. -/
lemma empty_iff_qf_realClosure [QE] {ι : Type*} {p : (ι → ℝ) → Prop} :
    SA ∅ p ↔ QF (algebraMap (algebraicClosure ℚ ℝ) ℝ) p :=
  ⟨fun h => h.qf_empty _, fun h => h.sa fun x => real_closure x⟩

/-! ## Uniform algebraic dependence

A semialgebraic image of a subset of real n-space in complex m-space
entirely satisfies a nontrivial polynomial relation if n < m. This is for
low-dimensional support results for periods.

By QE each real (or imaginary) output coordinate is algebraic over the
input coordinates. Importantly we get *finitely many possible polynomial
certificates* for this algebraicity. Thus it remains true in ultrapowers.
Now take a generic point of the image (if there is no polynomial relation),
in an ultrapower. This contradicts the transcendence degree bound there.
-/

section

variable {ι : Type*}

/-- Polynomial equations for a real semialgebraic function. At each
point, at least one of these finitely many polynomials specializes to a
nonzero polynomial vanishing at the function value. No assumption on the
domain subset. -/
lemma polynomial_tests [QE] {D : Set (ι → ℝ)} {f : D → ℝ} (hf : SA k f)
    (e : R →+* ℝ) (he : ∀ x ∈ k, x ∈ e.range) :
    ∃ s : Finset (Polynomial (MvPolynomial ι R)), ∀ x : D,
      ∃ P ∈ s,
        P.map (MvPolynomial.eval₂Hom e x.val) ≠ 0 ∧
        P.eval₂ (MvPolynomial.eval₂Hom e x.val) (f x) = 0 := by
  let base := fun z : Option ι → ℝ => fun i => z (some i)
  let p := fun z => base z ∈ D
  have h : SA k (fun z : Subtype p => f ⟨base z.val,z.property⟩ = z.val none) := by
    unfold base; sadef
  obtain ⟨q,hq,h⟩ := h.extend_pred
  let b : Option ι → Polynomial (MvPolynomial ι R) :=
    fun i => i.elim Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j))

  obtain ⟨s,hs⟩ := (hq.qf_of_mem he).curve MvPolynomial.C b
  refine ⟨s, fun x => ?_⟩
  rcases hs (MvPolynomial.eval₂Hom e x.val) (by simp) (f x) with hbad|hgood
  · have heq (t : ℝ) :
        q (fun i => (b i).eval₂ (MvPolynomial.eval₂Hom e x.val) t) ↔ f x = t := by
      have eq : (fun i => (b i).eval₂ (MvPolynomial.eval₂Hom e x.val) t) =
          fun i => i.elim t x.val := by
        funext i
        cases i <;> simp [b]
      rw [eq]
      exact (h ⟨fun i => i.elim t x.val,x.property⟩).symm
    simp only [heq] at hbad
    obtain ⟨y,hy,hy'⟩ := ((hbad.filter_mono (nhdsWithin_le_nhds (s := {f x}ᶜ))).and
      self_mem_nhdsWithin).exists
    exact (hy' (hy.mp trivial).symm).elim
  · exact hgood

variable {A : Type*} (u : Ultrafilter A)

private noncomputable def toU : (A → ℝ) →+* Germ (u : Filter A) ℂ :=
  (Germ.coeRingHom _).comp (RingHom.pi fun x =>
    Complex.ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) x))

private lemma zero_iff (f : A → ℝ) :
    toU u f = 0 ↔ ∀ᶠ x in (u : Filter A), f x = 0 := by
  change (↑(fun x => (f x : ℂ)) : Germ (u : Filter A) ℂ) = ↑(fun _ : A => (0 : ℂ)) ↔ _
  simp only [Germ.coe_eq, EventuallyEq, Complex.ofReal_eq_zero]

/-- A finite certificate of algebraicity is preserved in ultrapowers. -/
private lemma transfer (f : A → ℝ) (s : Finset (Polynomial S)) (g : S →+* (A → ℝ))
    (h : ∀ x, ∃ P ∈ s,
      P.map ((Pi.evalRingHom (fun _ => ℝ) x).comp g) ≠ 0 ∧
        P.eval₂ ((Pi.evalRingHom (fun _ => ℝ) x).comp g) (f x) = 0) :
    ∃ P : Polynomial S, P.map ((toU u).comp g) ≠ 0 ∧
      P.eval₂ ((toU u).comp g) (toU u f) = 0 := by
  let evalx := Pi.evalRingHom (fun _ : A => ℝ)
  have h : ∃ᶠ x in (u : Filter A), ∃ P : {P // P ∈ s},
      P.val.map ((evalx x).comp g) ≠ 0 ∧ (P.val.eval₂ g f) x = 0 := by

    apply Eventually.frequently
    refine Eventually.of_forall fun x => ?_
    obtain ⟨P,hp,h1,h2⟩ := h x
    exact ⟨⟨P,hp⟩,h1,(Polynomial.hom_eval₂ P g (evalx x) f).trans h2⟩
  obtain ⟨⟨P,_⟩,h⟩ := frequently_exists.mp h
  refine ⟨P,fun e => ?_,?_⟩
  · have hzero : ∀ᶠ x in (u : Filter A), ∀ i ∈ P.support, g (P.coeff i) x = 0 :=
      (eventually_all_finset _).mpr fun i _ => (zero_iff u _).mp (by
        rw [← RingHom.comp_apply, ← Polynomial.coeff_map, e, Polynomial.coeff_zero])
    obtain ⟨x,⟨hne,_⟩,hx⟩ := (h.and_eventually hzero).exists
    apply hne
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : P.coeff i = 0
    · rw [hi, map_zero]
    · exact hx i (Polynomial.mem_support_iff.mpr hi)
  · rw [← Polynomial.hom_eval₂, zero_iff]
    exact (Ultrafilter.frequently_iff_eventually.mp h).mono fun _ h => h.2

variable {D : Set (ι → ℝ)}

private noncomputable def coordU (u : Ultrafilter D) (i : ι) :=
  toU u (fun x => x.val i)

private lemma realU [QE] {f : D → ℝ} (hf : SA ∅ f) (u : Ultrafilter D) :
    IsAlgebraic (Algebra.adjoin ℤ (Set.range (coordU u))) (toU u f) := by
  obtain ⟨s,hs⟩ := hf.polynomial_tests (Int.castRingHom ℝ) (fun _ h => h.elim)
  let g := MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i (x : D) => x.val i)
  obtain ⟨P,hp,h⟩ := transfer u f s g fun x => by
    have : (Pi.evalRingHom (fun _ => ℝ) x).comp g =
        MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.val := by
      ext <;> simp [g]
    rw [this]
    exact hs x
  let T := Algebra.adjoin ℤ (Set.range (coordU u))
  let e := MvPolynomial.eval₂Hom (Int.castRingHom T)
    (fun i => ⟨coordU u i, Algebra.subset_adjoin (mem_range_self _)⟩)
  have eq : (algebraMap T _).comp e = (toU u).comp g := by
    ext <;> simp [e, g]
    rfl
  refine ⟨P.map e, fun hz => hp ?_, ?_⟩
  · rw [← eq, ← Polynomial.map_map, hz, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, eq]
    exact h

private lemma complexU [QE] {f : D → ℂ} (hf : SA ∅ f) (u : Ultrafilter D) :
    IsAlgebraic (Algebra.adjoin ℤ (Set.range (coordU u))) (Germ.coeRingHom u f) := by
  let i := fun _ : D => Complex.I
  have hi : (Germ.coeRingHom u i) ^ 2 = -1 := by
    have : i ^ 2 = -1 := funext fun _ => Complex.I_sq
    rw [← map_pow, this, map_neg, map_one]
  have heq : Germ.coeRingHom u f =
      (toU u (fun x => (f x).re)) + (toU u (fun x => (f x).im)) * Germ.coeRingHom u i :=
    congrArg (Germ.coeRingHom u) (show f = (fun x => ((f x).re : ℂ) + (f x).im * i x)
      from funext fun x => (Complex.re_add_im (f x)).symm)
  rw [heq]
  exact (realU hf.re u).add ((realU hf.im u).mul
    (.of_pow (n := 2) (by decide) (by rw [hi]; exact isAlgebraic_one.neg)))


variable {J : Type*}

open AlgebraicIndependent in
private lemma dimension_le [Fintype ι] [Fintype J] {T : Type*} [Field T]
    (x : ι → T) (y : J → T) (h : AlgebraicIndependent ℤ y)
    (a : ∀ j, IsAlgebraic (Algebra.adjoin ℤ (Set.range x)) (y j)) :
    Fintype.card J ≤ Fintype.card ι := by
  classical
  have : FaithfulSMul ℤ T := (faithfulSMul_iff_algebraMap_injective _ _).mpr h.algebraMap_injective
  have hsub : Set.range y ⊆ (matroid ℤ T).closure (Set.range x) := by
    rw [matroid_closure_eq]
    rintro _ ⟨j,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (a j)
  have hi := matroid_indep_iff.mpr h.to_subtype_range
  have hle := hi.cardinalMk_le_cRk_of_subset hsub
  rw [Matroid.cRk_closure] at hle
  have hle := hle.trans (Matroid.cRk_le_cardinalMk ..)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le] at hle
  rw [Fintype.card_congr (Equiv.ofInjective y h.injective)]
  exact hle.trans (Fintype.card_range_le x)

private lemma independent {T : Type*} [CommRing T] [Algebra ℤ T]
    (y : J → T) (e : MvPolynomial J ℤ →+* T) (he : ∀ j, e (MvPolynomial.X j) = y j)
    (h : ∀ p, p ≠ 0 → e p ≠ 0) : AlgebraicIndependent ℤ y := by
  have : e = (MvPolynomial.aeval y).toRingHom := by ext <;> simp [he]
  subst e
  exact algebraicIndependent_iff.mpr fun p hz => of_not_not fun hp => h p hp hz

private lemma ultra_exists (f : A → J → ℂ)
    (h : ∀ p : MvPolynomial J ℤ, p ≠ 0 → ∃ x, MvPolynomial.aeval (f x) p ≠ 0) :
    ∃ u : Ultrafilter A,
      AlgebraicIndependent ℤ (fun j => Germ.coeRingHom u (fun x => f x j)) := by
  classical
  let opens : Set (Set A) := {s | ∃ p : MvPolynomial J ℤ,
    p ≠ 0 ∧ s = {x | MvPolynomial.aeval (f x) p ≠ 0}}
  obtain ⟨u,hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty opens fun t ht => by
    choose p hp he using fun s : t => ht s.property
    obtain ⟨x,hx⟩ := h (∏ s : t, p s) (Finset.prod_ne_zero_iff.mpr fun s _ => hp s)
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    refine ⟨x,Set.mem_sInter.mpr fun s hs => ?_⟩
    rw [show s = _ from he ⟨s,hs⟩]
    exact hx _ (Finset.mem_univ _)
  let g := RingHom.pi (fun x => (MvPolynomial.aeval (R := ℤ) (f x)).toRingHom)
  refine ⟨u, independent _ ((Germ.coeRingHom u).comp g) ?_ ?_⟩
  · intro j
    rw [RingHom.comp_apply]
    apply congrArg
    funext x
    exact MvPolynomial.aeval_X _ _
  · intro p hp hz
    have hz' : g p =ᶠ[(u : Filter A)] 0 := Germ.coe_eq.mp hz
    have hne : ∀ᶠ x in (u : Filter A), (g p) x ≠ 0 := hu ⟨p,hp,rfl⟩
    obtain ⟨x,hx,hx'⟩ := (hne.and hz').exists
    exact hx hx'

/-- A semialgebraic image of a subset of real n-space, in complex m-space
with n < m, is contained in the zero set of a nonzero integer polynomial.
Here semialgebraic means defined over the algebraic numbers. -/
lemma relation [QE] [Fintype ι] [Fintype J] {f : D → J → ℂ} (hf : SA ∅ f)
    (h : Fintype.card ι < Fintype.card J) :
    ∃ p : MvPolynomial J ℤ, p ≠ 0 ∧ ∀ x, MvPolynomial.aeval (f x) p = 0 := by
  by_contra! bad
  obtain ⟨u,hu⟩ := ultra_exists f bad
  exact h.not_ge (dimension_le (coordU u) _ hu fun j => complexU (hf.app j) u)

end

end OAI.NumberTheory.Transcendence.Geo.SA
