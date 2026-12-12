module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootEquations
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard

/-!
# Geometric components of the simultaneous root cover

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct

/-! ## Clopen summands -/

namespace Clopen

variable {A B : Type} [CommRing A] [CommRing B]

lemma of_bijective {f : A →+* B} (hf : Function.Bijective f) : Clopen f :=
  .of_etale (.of_bijective hf) hf.surjective

variable {R : Type} [CommRing R] [Algebra R A] [Algebra R B] {f : A →ₐ[R] B}

open Algebra.TensorProduct in
-- As for kernels of extensions in Mathlib.RingTheory.Extension.Basic
lemma baseChange (h : Clopen f.toRingHom) (S : Type) [CommRing S] [Algebra R S] :
    Clopen (map (AlgHom.id S S) f).toRingHom where
  surj := LinearMap.lTensor_surjective S (g := f.toLinearMap) h.surj
  kernel := by
    obtain ⟨e, he, hk⟩ := h.kernel
    refine ⟨_, he.map (includeRight (A := S)), ?_⟩
    change RingHom.ker f = _ at hk
    refine Eq.trans (lTensor_ker f h.surj) ?_
    rw [hk, Ideal.map_span, Set.image_singleton]

/-- If a connected affine hits this summand, it factors through it. -/
lemma factor (h : Clopen f.toRingHom) {C : Type} [CommRing C] [Algebra R C]
    (conn : ∀ z : C, IsIdempotentElem z → z = 0 ∨ z = 1)
    (g : A →ₐ[R] C)
    {K : Type} [CommRing K] [Nontrivial K] (b : B →+* K) (c : C →+* K)
    (heq : ∀ a, b (f a) = c (g a)) :
    ∃ q : B →ₐ[R] C, q.comp f = g := by
  refine ⟨_, AlgHom.liftOfSurjective_comp f h.surj g ?_⟩
  obtain ⟨e, he, hk⟩ := h.kernel
  have fe : f e = 0 := (show e ∈ RingHom.ker f.toRingHom by
    rw [hk]; exact Ideal.subset_span rfl)
  rw [hk, Ideal.span_singleton_le_iff_mem]
  apply (conn _ (he.map g)).resolve_right
  intro h1
  simpa [fe, h1] using heq e

end Clopen

variable {ι σ : Type} [Fintype ι] {idx : σ → ι} {e : Equations idx}
variable {E : Type} [Field E]
variable {A B : Type} [CommRing A] [Algebra E A] [CommRing B] [Algebra E B]
variable {a : ι → A} {b : ι → B}

open MvPolynomial

namespace Equations.Face

lemma domain (ha : e.Face E a) : IsDomain A := ha.geometric.domain

lemma solves (ha : e.Face E a) : e.Solves (a ∘ idx) a := by
  obtain ⟨R, _, _, u, hu, f, rfl, -⟩ := ha.factor
  exact hu.solves.map f.toRingHom

lemma of_total (ha : e.Face E a) (hb : e.Total E b) :
    ∃ f : B →ₐ[E] A, f ∘ b = a ∧ Clopen f.toRingHom := by
  obtain ⟨R, _, _, u, hu, f, rfl, cf⟩ := ha.factor
  obtain ⟨g, rfl⟩ := hb.equiv hu
  exact ⟨f.comp g.toAlgHom, rfl, cf.comp (.of_bijective g.bijective)⟩

lemma ext (ha : e.Face E a) {f g : A →ₐ[E] B} (h : f ∘ a = g ∘ a) : f = g := by
  obtain ⟨R, _, _, u, hu, p, rfl, cp⟩ := ha.factor
  have : f.comp p = g.comp p := hu.ext h
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := cp.surj x
  exact DFunLike.congr_fun this y

open Algebra.TensorProduct in
lemma baseChange (ha : e.Face E a) (L : Type) [Field L] [Algebra E L] :
    e.Face L (fun i => 1 ⊗ₜ[E] a i : ι → L ⊗[E] A) where
  geometric := ha.geometric.extend L
  factor := by
    obtain ⟨R, _, _, u, hu, p, rfl, cp⟩ := ha.factor
    exact ⟨_, _, _, _, hu.baseChange L, map (AlgHom.id L L) p, by ext; simp, cp.baseChange L⟩

section Hit

variable {K : Type} [CommRing K] [Algebra E K] [Nontrivial K]

/-- Solving over a connected ring: to land in this component it
suffices to land there at a single point. -/
lemma of_hit (ha : e.Face E a) (sol : e.Solves (b ∘ idx) b)
    (conn : ∀ z : B, IsIdempotentElem z → z = 0 ∨ z = 1)
    (x : A →ₐ[E] K) (y : B →ₐ[E] K) (heq : x ∘ a = y ∘ b) :
    ∃ f : A →ₐ[E] B, f ∘ a = b := by
  obtain ⟨R, _, _, u, hu, p, rfl, cp⟩ := ha.factor
  obtain ⟨q, rfl⟩ := (hu.universal _ sol).exists
  have h : x.comp p = y.comp q := hu.ext heq
  obtain ⟨f, rfl⟩ := cp.factor conn q x.toRingHom y.toRingHom (DFunLike.congr_fun h)
  exact ⟨f, rfl⟩

lemma equiv (ha : e.Face E a) (hb : e.Face E b)
    (x : A →ₐ[E] K) (y : B →ₐ[E] K) (heq : x ∘ a = y ∘ b) :
    ∃ f : A ≃ₐ[E] B, f ∘ a = b := by
  have := ha.domain
  have := hb.domain
  obtain ⟨f, rfl⟩ := ha.of_hit hb.solves
    (fun _ => IsIdempotentElem.iff_eq_zero_or_one.mp) x y heq
  obtain ⟨g, hg⟩ := hb.of_hit ha.solves
    (fun _ => IsIdempotentElem.iff_eq_zero_or_one.mp) y x heq.symm
  exact ⟨AlgEquiv.ofAlgHom f g (hb.ext (congrArg (f ∘ ·) hg)) (ha.ext hg), rfl⟩

end Hit

lemma fraction (ha : e.Face E a) (x : A) :
    ∃ (n : ℕ) (P : MvPolynomial ι E), x * e.den a ^ n = aeval a P := by
  obtain ⟨R, _, _, u, hu, p, rfl, cp⟩ := ha.factor
  obtain ⟨y, hy : p _ = _⟩ := cp.surj x
  obtain ⟨n, P, h⟩ := hu.fraction y
  have d : p (e.den u) = e.den (p ∘ u) := map_den _ p.toRingHom
  refine ⟨n, P, ?_⟩
  rw [← hy, ← d, ← map_pow, ← map_mul, h, comp_aeval_apply]
  rfl

lemma divisor_unit (ha : e.Face E a) :
    IsUnit (algebraMap (coordAlg E a) A (e.divisor E a)) := by
  rw [divisor_den]
  exact ha.solves.good

lemma localized (ha : e.Face E a) : IsLocalization.Away (e.divisor E a) A := by
  apply IsLocalization.Away.mk _ ha.divisor_unit
  · intro x
    obtain ⟨n, P, h⟩ := ha.fraction x
    have : aeval a P ∈ Algebra.adjoin E (Set.range a) := by
      rw [← aeval_range]
      exact ⟨_, rfl⟩
    exact ⟨n, ⟨_, this⟩, by rw [divisor_den, h]; rfl⟩
  · intro a b h
    obtain rfl : a = b := Subtype.ext h
    exact ⟨0, rfl⟩

lemma generates (ha : e.Face E a) (L : Type) [Field L] [Algebra E L] [Algebra A L]
    [IsScalarTower E A L] [IsFractionRing A L] :
    IntermediateField.adjoin E (Set.range (algebraMap A L ∘ a)) = ⊤ := by
  let f := IsScalarTower.toAlgHom E A L
  let M := IntermediateField.adjoin E (Set.range (f ∘ a))
  let j := algebraMap (coordAlg E a) A
  have sub : coordAlg E a ≤ M.toSubalgebra.comap f := by
    rw [coordAlg, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
  have h (x : A) : f x ∈ M := by
    have := ha.localized
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (e.divisor E a) x
    have eq : f x = f (j y) / f (j (e.divisor E a)) ^ n := by
      rw [eq_div_iff (pow_ne_zero n (ha.divisor_unit.map f).ne_zero), ← map_pow, ← map_mul]
      exact congrArg f hy
    rw [eq]
    exact M.div_mem (sub y.prop) (pow_mem (show f (j _) ∈ M from sub (e.divisor E a).prop) n)
  apply top_unique
  intro x _
  obtain ⟨y, z, _, rfl⟩ := IsFractionRing.div_surjective A x
  exact M.div_mem (h y) (h z)

theorem facts [Finite σ] (ha : e.Face E a) : e.Facts E a := by
  have := ha.domain
  have := ha.solves.good.domain E
  obtain ⟨R, _, _, u, _, hu, _, hu', _, _, _, rk⟩ := e.exists_total E
  obtain ⟨p, rfl, hp⟩ := ha.of_total hu
  let q := p.comp (IsScalarTower.toAlgHom E (e.U E) R)
  let := p.toAlgebra
  let := q.toAlgebra
  have : IsScalarTower (e.U E) R A := .of_algebraMap_eq' rfl
  have tower : IsScalarTower E (e.U E) A :=
    .of_algebraMap_eq fun _ => (q.commutes _).symm
  have : Algebra.Etale R A := hp.etale
  have et : Algebra.Etale (e.U E) A := .comp _ R _
  let f := (IsScalarTower.toAlgHom (e.U E) R A).toLinearMap
  have fin := Module.Finite.of_surjective f hp.surj
  have pos : 0 < Module.finrank (e.U E) A := Module.finrank_pos
  have := e.smooth_U E
  have coord (j : σ) : algebraMap (e.U E) A (e.param E j) = (p ∘ u) (idx j) :=
    congrArg p (hu' j)
  refine ⟨ha.solves, .comp E (e.U E) A, ha.domain, ⟨_, tower, coord, fin, et, pos, ?_⟩,
    ha.localized, ha.generates, ha.baseChange, ?_⟩
  · exact (LinearMap.finrank_le_finrank_of_surjective (f := f) hp.surj).trans rk.le
  · intro L _ _ _ x hx
    obtain ⟨g, hg⟩ := hx.lift E
    let := g.toAlgebra
    have : IsScalarTower E (e.U E) L := .of_algebraMap_eq fun _ => (g.commutes _).symm
    rw [← etale_card (e.U E) A L] at pos
    obtain ⟨φ⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨φ.restrictScalars E, fun j => by rw [← coord]; exact (φ.commutes _).trans (hg j)⟩

end Equations.Face

theorem Faces.of_prerequisites : Faces := by
  intro ι σ _ _ idx e E _ _ A _ _ a ha
  exact ha.facts

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
