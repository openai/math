module

public import OAI.Yamabe.Gauge.ComplexPairOrientation
public import OAI.Yamabe.Degree.AbsoluteCount
public import OAI.Yamabe.Degree.Transfer
import OAI.Yamabe.Degree.AbsoluteDegree
import OAI.Yamabe.Degree.Naturality
import OAI.Yamabe.Degree.SignedDegree

/-!
# Signed degree from a complex structure

The infinitesimal action and linearization commute with the complex structures modulo compact
operators. Their induced orientation gives a signed degree, defined to be zero when the degree
hypotheses fail.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

@[expose] section

/-- Every linearization is complex modulo compact operators. -/
def EssentiallyComplexSymbol (a : AffineAction G X) (f : X → Y)
    (jg : ComplexStructure (Lie G)) (jx : ComplexStructure X) (jy : ComplexStructure Y) : Prop :=
  ∀ x, (linearization a f x).EssentiallyComplex jg jx jy

def complexOrientation (a : AffineAction G X) (f : X → Y)
    (jg : ComplexStructure (Lie G)) (jx : ComplexStructure X) (jy : ComplexStructure Y) : OrientationField a f :=
  fun x => (linearization a f x).essentiallyComplexOrientation jg jx jy

open Classical in
/-- Signed degree with orientation from a complex symbol.
Zero if degree is not defined. -/
def complexDegree (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) (K : Set X)
    (jg : ComplexStructure (Lie G)) (jx : ComplexStructure X) (jy : ComplexStructure Y) : ℤ :=
  if FredholmEquation a b f 0 ∧ Orientable a b f then degree a b f K (complexOrientation a f jg jx jy) else 0

end

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {K : Set X}
    {jg : ComplexStructure (Lie G)} {jx : ComplexStructure X} {jy : ComplexStructure Y} {i : ℤ}

omit [CompleteSpace X] in
theorem complexDegree_eq (hf : FredholmEquation a b f 0) (hor : Orientable a b f) :
    complexDegree a b f K jg jx jy = degree a b f K (complexOrientation a f jg jx jy) := by
  rw [complexDegree, ite_eq_left ⟨hf, hor⟩]

omit [CompleteSpace X] in
theorem absDegree?_eq_none_iff :
    absDegree? a b f K = none ↔ ¬ (FredholmEquation a b f 0 ∧ Orientable a b f) := by
  simp [absDegree?]

omit [CompleteSpace X] in
theorem complexDegree_eq_zero (h : absDegree? a b f K = none) :
    complexDegree a b f K jg jx jy = 0 := by
  rw [complexDegree, ite_eq_right (absDegree?_eq_none_iff.mp h)]

theorem EssentiallyComplexSymbol.continuous_complexOrientation
    (hs : EssentiallyComplexSymbol a f jg jx jy) (hf : FredholmEquation a b f i) :
    ContinuousOrientation a f (complexOrientation a f jg jx jy) := by
  obtain ⟨_, ho⟩ := hf.exists_orient
  intro x
  exact PairOrientationLimit.essentiallyComplexOrientation (ho x).tends tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (hf.fredholm x) (hs x) (.of_forall hf.fredholm) (.of_forall hs)

theorem EssentiallyComplexSymbol.valid (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hf : FredholmEquation a b f 0) (hor : Orientable a b f) (hk : IsolatedLocus a f K) :
    OrientedEquation a b f K (complexOrientation a f jg jx jy) :=
  hf.valid hor (hs.continuous_complexOrientation hf) hk

theorem complexDegree_natAbs (hk : IsolatedLocus a f K) (hs : EssentiallyComplexSymbol a f jg jx jy) :
    (complexDegree a b f K jg jx jy).natAbs = (absDegree? a b f K).getD 0 := by
  by_cases h : FredholmEquation a b f 0 ∧ Orientable a b f
  · rw [complexDegree_eq h.1 h.2, absDegree?, ite_eq_left h,
      h.1.absoluteDegree_eq h.2 hk (hs.continuous_complexOrientation h.1)]
    rfl
  · rw [complexDegree, ite_eq_right h, absDegree?, ite_eq_right h]
    rfl

theorem complexDegree_union {K' : Set X}
    (hk : IsolatedLocus a f K) (hk' : IsolatedLocus a f K') (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hd : Disjoint K K') :
    complexDegree a b f (K ∪ K') jg jx jy =
      complexDegree a b f K jg jx jy + complexDegree a b f K' jg jx jy := by
  by_cases h : FredholmEquation a b f 0 ∧ Orientable a b f
  · simp_rw [complexDegree_eq h.1 h.2]
    exact (hs.valid h.1 h.2 hk).degree_union (hs.valid h.1 h.2 hk') hd
  · simp [complexDegree, h]

theorem complexDegree_partition (hk : IsolatedLocus a f K)
    (hs : EssentiallyComplexSymbol a f jg jx jy)
    {ι : Type*} (s : ι → Set X)
    (hv : ∀ i, IsolatedLocus a f (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (he : K = ⋃ i, s i) :
    complexDegree a b f K jg jx jy = ∑ᶠ i, complexDegree a b f (s i) jg jx jy := by
  by_cases h : FredholmEquation a b f 0 ∧ Orientable a b f
  · simp_rw [complexDegree_eq h.1 h.2]
    exact (hs.valid h.1 h.2 hk).degree_partition s hv hd he
  · simp [complexDegree, h]

/-! ## Families -/

theorem complexDegree_family_vary {P : Type} [TopologicalSpace P] [PreconnectedSpace P]
    {f : P → X → Y} {K : P → Set X}
    {jg : P → ComplexStructure (Lie G)} {jx : P → ComplexStructure X} {jy : P → ComplexStructure Y}
    (hg : ∀ p, ∃ i, FredholmEquation a b (f p) i) (hc : ∀ p x, SmoothFamilyAt f p x)
    (hk : ∀ p, IsolatedFamilyAt a f K p)
    (hs : ∀ p, EssentiallyComplexSymbol a (f p) (jg p) (jx p) (jy p))
    (hjg : Continuous jg) (hjx : Continuous jx) (hjy : Continuous jy) (p q : P) :
    complexDegree a b (f p) (K p) (jg p) (jx p) (jy p) =
      complexDegree a b (f q) (K q) (jg q) (jx q) (jy q) := by
  have habs := absDegree?_family hg hc hk p
  by_cases h : absDegree? a b (f p) (K p) = none
  · rw [complexDegree_eq_zero h, complexDegree_eq_zero ((habs q).symm.trans h)]
  have H (r : P) : FredholmEquation a b (f r) 0 ∧ Orientable a b (f r) := by
    have h' : ¬ absDegree? a b (f r) (K r) = none := (habs r) ▸ h
    rwa [absDegree?_eq_none_iff, not_not] at h'
  rw [complexDegree_eq (H p).1 (H p).2, complexDegree_eq (H q).1 (H q).2]
  apply family_degree_eq (o := fun r => complexOrientation a (f r) (jg r) (jx r) (jy r))
  intro r
  refine ⟨hk r, (H r).1.aGood, (H r).1.bGood, (H r).1.equiv, fun _ _ =>
    .of_forall fun z => ?_⟩
  obtain ⟨t, x⟩ := z
  have Ht := (H t).1.soundAt (H t).2 ((hs t).continuous_complexOrientation (H t).1) x
  exact ⟨hc t x, Ht.fredholm, Ht.index, Ht.respects,
    PairOrientationLimit.essentiallyComplexOrientation ((hc t x).continuousAt_linearization a)
      ((hjg.comp continuous_fst).continuousAt)
      ((hjx.comp continuous_fst).continuousAt)
      ((hjy.comp continuous_fst).continuousAt)
      Ht.fredholm (hs t x) (.of_forall fun z => (H _).1.fredholm _) (.of_forall fun z => hs ..)⟩

theorem complexDegree_family {P : Type} [TopologicalSpace P] [PreconnectedSpace P]
    {f : P → X → Y} {K : P → Set X}
    (hg : ∀ p, ∃ i, FredholmEquation a b (f p) i) (hc : ∀ p x, SmoothFamilyAt f p x)
    (hk : ∀ p, IsolatedFamilyAt a f K p)
    (hs : ∀ p, EssentiallyComplexSymbol a (f p) jg jx jy) (p q : P) :
    complexDegree a b (f p) (K p) jg jx jy = complexDegree a b (f q) (K q) jg jx jy :=
  complexDegree_family_vary hg hc hk hs continuous_const continuous_const continuous_const p q

/-! ## Transfer -/

variable {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    {jy' : ComplexStructure Y'}

theorem Transfer.complexDegree_eq
    {H X' : Type}
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    {a' : AffineAction H X'} {b' : SmoothRepresentation H Y'} {f' : X' → Y'} {K' : Set X'}
    {jg' : ComplexStructure (Lie H)} {jx' : ComplexStructure X'}
    {ρ : G →G H} {F : X → X'} {A : X → Y →L[ℝ] Y'} {d : ℕ}
    (h : Transfer a b f K a' b' f' K' ρ F A d)
    (hk : IsolatedLocus a f K) (hk' : IsolatedLocus a' f' K')
    (hs : EssentiallyComplexSymbol a f jg jx jy) (hs' : EssentiallyComplexSymbol a' f' jg' jx' jy')
    (hne : absDegree? a b f K = none ↔ absDegree? a' b' f' K' = none)
    (hm : Matches a f K a' f' F A (complexOrientation a f jg jx jy) (complexOrientation a' f' jg' jx' jy')) :
    complexDegree a b f K jg jx jy = d * complexDegree a' b' f' K' jg' jx' jy' := by
  by_cases h0 : absDegree? a b f K = none
  · rw [complexDegree_eq_zero h0, complexDegree_eq_zero (hne.mp h0), mul_zero]
  have h1 := hne.not.mp h0
  rw [absDegree?_eq_none_iff, not_not] at h0 h1
  rw [Degree.complexDegree_eq h0.1 h0.2, Degree.complexDegree_eq h1.1 h1.2]
  exact h.degree_eq (hs.valid h0.1 h0.2 hk) (hs'.valid h1.1 h1.2 hk') hm

/-! ## Range transformations -/

variable {b' : SmoothRepresentation G Y'} {f' : X → Y'}

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Y'] in
theorem equationIso_post (a : AffineAction G X)
    (hf : ContDiff ℝ ∞ f)
    (e : Y ≃L[ℝ] Y') (he : ∀ x, e (f x) = f' x) (x) :
    (linearization a f x).Iso (linearization a f' x) (.refl ..) e (.refl ..) := by
  have hd : fderiv ℝ f' x = e.toContinuousLinearMap ∘L fderiv ℝ f x := by
    have heq : e ∘ f = f' := funext he
    rw [← heq]
    exact (e.toContinuousLinearMap.hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact ⟨fun _ => rfl, fun v => DFunLike.congr_fun hd v⟩

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Y'] in
theorem EssentiallyComplexSymbol.post (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hf : ContDiff ℝ ∞ f)
    (e : Y ≃L[ℝ] Y') (he : ∀ x, e (f x) = f' x)
    (hj : ∀ y, e (jy y) = jy' (e y)) :
    EssentiallyComplexSymbol a f' jg jx jy' :=
  fun x => (equationIso_post a hf e he x).essentiallyComplex (hs x) (fun _ => rfl) hj (fun _ => rfl)

/-- Postcomposition by a family of linear maps invertible and intertwining
on the relevant zero set. We assume the two problems simultaneously have
defined or undefined degree. -/
theorem complexDegree_post_vary (h : FredholmEquation a b f i)
    (hk : IsolatedLocus a f K) (hk' : IsolatedLocus a f' K)
    (hs : EssentiallyComplexSymbol a f jg jx jy) (hs' : EssentiallyComplexSymbol a f' jg jx jy')
    (A : X → Y →L[ℝ] Y') (he : ∀ g x y, A (a.act g x) (b.lin g y) = b'.lin g (A x y))
    (ha : ContDiff ℝ ∞ A) (hf : ∀ x, A x (f x) = f' x)
    (hi : ∀ x ∈ K, ∃ e : Y ≃L[ℝ] Y', A x = e.toContinuousLinearMap ∧
      ∀ y, e (jy y) = jy' (e y))
    (hne : absDegree? a b f K = none ↔ absDegree? a b' f' K = none) :
    complexDegree a b f K jg jx jy = complexDegree a b' f' K jg jx jy' := by
  have iso (x) (hx : x ∈ K) (e : Y ≃L[ℝ] Y') (hA : A x = e.toContinuousLinearMap) :
      (linearization a f x).Iso (linearization a f' x) (.refl ..) e (.refl ..) := by
    refine ⟨fun _ => rfl, fun v => ?_⟩
    change fderiv ℝ f' x v = e (fderiv ℝ f x v)
    rw [← (funext hf), ((ha.differentiable (by simp) x).hasFDerivAt.clm_apply
      (h.sm.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [hk.zero x hx, hA]
  have ht : Transfer a b f K a b' f' K (.id G) id A 1 :=
    ⟨fun _ _ => rfl, he, fun _ _ => .of_forall fun _ => contDiffAt_id,
      fun _ _ => .of_forall fun _ => ha.contDiffAt,
      fun _ _ => .of_forall fun x => (hf x).symm, fun x hx => by
        obtain ⟨e, hA, _⟩ := hi x hx
        rw [fderiv_id, hA]
        exact (iso x hx e hA).quasi,
      mapsTo_id _, covers_one (fun _ _ _ _ h => h) (fun x hx => ⟨x, hx, rfl⟩)⟩
  apply Eq.trans _ (one_mul _)
  apply ht.complexDegree_eq hk hk' hs hs' hne
  intro x hx
  obtain ⟨e, hA, hj⟩ := hi x hx
  rw [fderiv_id, hA]
  have hi := iso x hx e hA
  have hfree := h.equiv.free h.aGood (h.fredholm x) (hk.zero x hx) (hk.free x hx)
  exact Eq.trans (congrArg (· (complexOrientation a f jg jx jy x)) (hi.quasiTransport_eq_isoTransport hfree))
    (hi.map_essentiallyComplexOrientation (h.fredholm x) (hs x) (fun _ => rfl) hj (fun _ => rfl))

theorem complexDegree_post (h : FredholmEquation a b f i) (hk : IsolatedLocus a f K)
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x)
    (hs : EssentiallyComplexSymbol a f jg jx jy) (hj : ∀ y, e (jy y) = jy' (e y)) :
    complexDegree a b f K jg jx jy = complexDegree a b' f' K jg jx jy' := by
  have hz (x) : f x = 0 ↔ f' x = 0 := by rw [← hf, map_eq_zero_iff _ e.injective]
  have hk' : IsolatedLocus a f' K :=
    ⟨hk.stable, fun x hx => (hz x).mp (hk.zero x hx), hk.free, hk.compact,
      fun x hx => (hk.isolated x hx).mono fun y hy he => hy ((hz y).mpr he)⟩
  exact complexDegree_post_vary h hk hk' hs (hs.post h.sm e hf hj)
    (fun _ => _) (fun g _ => he g) contDiff_const hf (fun _ _ => ⟨e, rfl, hj⟩)
    (by rw [absDegree?_post h hk e he hf])

theorem complexDegree_zeros_post {A : Set X}
    (h : FredholmEquation a b f i) (hk : IsolatedLocus a f (zeros f A))
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x)
    (hs : EssentiallyComplexSymbol a f jg jx jy) (hj : ∀ y, e (jy y) = jy' (e y)) :
    complexDegree a b f (zeros f A) jg jx jy = complexDegree a b' f' (zeros f' A) jg jx jy' := by
  have heq : zeros f A = zeros f' A := by
    ext x
    change x ∈ A ∧ f x = 0 ↔ x ∈ A ∧ f' x = 0
    rw [← hf, map_eq_zero_iff _ e.injective]
  rw [complexDegree_post h hk e he hf hs hj, heq]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Y'] in
theorem EssentiallyComplexSymbol.fst {F : X → Y × Y'}
    (hs : EssentiallyComplexSymbol a F jg jx (jy.prod jy'))
    (hf : ContDiff ℝ ∞ F) :
    EssentiallyComplexSymbol a (fun x => (F x).1) jg jx jy := by
  intro x
  refine ⟨(hs x).1, ?_⟩
  change EssentiallyComplexLinear (fderiv ℝ (fun x => (F x).1) x) _ _
  rw [(hf.differentiable (by simp) x).hasFDerivAt.fst.fderiv]
  exact EssentiallyComplexLinear.comp (.of_comm fun _ => rfl) (hs x).2

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Y'] in
theorem EssentiallyComplexSymbol.row (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hf : ContDiff ℝ ∞ f)
    [FiniteDimensional ℝ Y'] (hf' : ContDiff ℝ ∞ f') (jy' : ComplexStructure Y') :
    EssentiallyComplexSymbol a (fun x => (f x, f' x)) jg jx (jy.prod jy') := by
  intro x
  refine ⟨(hs x).1, ?_⟩
  change EssentiallyComplexLinear (fderiv ℝ (fun x => (f x, f' x)) x) _ _
  rw [((hf.differentiable (by simp) x).hasFDerivAt.prodMk
    (hf'.differentiable (by simp) x).hasFDerivAt).fderiv]
  exact (hs x).2.prod EssentiallyComplexLinear.of_finite_right

end Yamabe.Degree

end

end

end OAI
