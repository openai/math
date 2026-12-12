module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Basic
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Geo.Affine.DetectionForms
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Pullback along thin images (weak skeletons)

Proof of `ThinPull` for paper 6. As in
`Geo.Affine.{LowDifferential,LowStalk,LowForms,DetectionForms}`
(reusing directly where applicable; adapting the code also).
Changes: work over more general fields; obtain desired vanishing in
each stalk using dimension as order height (= residual transcendence
degree), by taking the fraction field point.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton

variable {K : Type} [Field K]

/-! ## Algebra -/

section

open MvPolynomial
variable {ι : Type}

private lemma stable [CharZero K] (P : MvPolynomial ι K → Prop)
    (hc : ∀ z, P (C z) → z = 0)
    (hd : ∀ p, P p → ∀ i, P (pderiv i p)) (p) (hp : P p) : p = 0 := by
  classical
  suffices ∀ n p, P p →
      (∀ m, n ≤ Finsupp.sum m (fun _ k => k) → p.coeff m = 0) → p = 0 by
    apply this (totalDegree p + 1) p hp
    intro m hm
    by_contra h
    exact (Nat.not_succ_le_self _) (hm.trans (le_totalDegree (mem_support_iff.mpr h)))
  intro n
  induction n with
  | zero =>
    intro p hp H
    ext m
    simpa using H m (Nat.zero_le _)
  | succ n ih =>
    intro p hp H
    have dp (i : ι) : pderiv i p = 0 := by
      apply ih _ (hd p hp i)
      intro m hm
      rw [coeff_pderiv, H, zero_mul]
      simpa [Finsupp.sum_add_index'] using Nat.add_le_add_right hm 1
    let z := p.coeff 0
    have e : p = C z := by
      ext m
      by_cases hm : m = 0
      · rw [hm, coeff_C, ite_eq_left rfl]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h
        exact hm (Finsupp.ext h)
      rw [coeff_C, ite_eq_right (Ne.symm hm)]
      have he := congrArg (fun r : MvPolynomial ι K => r.coeff (m - Finsupp.single i 1)) (dp i)
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi] at he
      exact (mul_eq_zero.mp he).resolve_right (by norm_cast)
    rw [e] at hp
    rw [e, hc _ hp, map_zero]

variable {A : Type} [CommRing A] [Algebra K A]

private lemma deriv_aeval (x : ι → A)
    (D : A →+ A) (deriv : ∀ a b, D (a*b) = a * D b + b * D a)
    (hK : ∀ z, D (algebraMap K A z) = 0)
    (i : ι) (h : ∀ j ≠ i, D (x j) = 0) (p : MvPolynomial ι K) :
    D (aeval x p) = D (x i) * aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [pderiv_C, map_zero, mul_zero, aeval_C, hK]
  | add _ _ hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, deriv, hp, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
    obtain rfl | hj := eq_or_ne j i
    · rw [pderiv_X_self, map_one]
      ring
    · rw [h j hj, pderiv_X_of_ne hj, map_zero]
      ring

variable [CharZero K] [IsDomain A]
variable {M N : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module.Projective A N]

private lemma alternating
    (d : A →+ M) (deriv : ∀ a b, d (a*b) = a • d b + b • d a)
    (hK : ∀ z, d (algebraMap K A z) = 0)
    (ω : M [⋀^ι]→ₗ[A] N) (x : ι → A)
    (h : ¬ AlgebraicIndependent K x) :
    ω (d ∘ x) = 0 := by
  classical
  apply Module.eval_apply_injective A
  apply LinearMap.ext
  intro φ
  let w := φ (ω (d ∘ x))
  change w = φ 0
  rw [map_zero]
  by_contra hw
  refine h (algebraicIndependent_iff.mpr (stable _ ?_ ?_))
  · intro z hz
    rw [aeval_C] at hz
    exact (map_eq_zero _).mp hz
  intro q hq i
  let f := φ.comp (ω.toMultilinearMap.toLinearMap (d ∘ x) i)
  let D := f.toAddMonoidHom.comp d
  have hD (a b : A) : D (a*b) = a * D b + b * D a := by
    change f (d _) = _
    rw [deriv, map_add, map_smul, map_smul]
    rfl
  have hii : D (x i) = w := by
    change φ (ω (Function.update (d ∘ x) i ((d ∘ x) i))) = _
    rw [Function.update_eq_self]
  have hji (j : ι) (ne : j ≠ i) : D (x j) = 0 := by
    change φ (ω (Function.update (d ∘ x) i ((d ∘ x) j))) = _
    rw [ω.map_eq_zero_of_eq _ (by simp [ne]) ne, map_zero]
  have hZ (z : K) : D (algebraMap K A z) = 0 := by
    change f (d _) = 0
    rw [hK, map_zero]
  have e := deriv_aeval x D hD hZ i hji q
  rw [hq, map_zero, hii] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hw

end

/-! ## Thinness gives algebraic dependence -/

section

variable {m : ℕ} {X Y : SchFT K} {A B : Type} [CommRing A] [CommRing B]

private def FreeAt (X : SchFT K) (x : X.X.pt A) [IsLocalRing A]
    (v : Fin m → X.X.Raw) : Prop :=
  letI := (X.π.pt x).toRingHom.toAlgebra
  AlgebraicIndependent K (x.eval ∘ v)

private lemma FreeAt_map_iff [IsLocalRing A] [IsLocalRing B]
    (x : X.X.pt A) {u : A →+* B} (hu : Function.Injective u)
    (v : Fin m → X.X.Raw)
    (hv : ∀ i z, X.X.RegAt z (v i)) :
    FreeAt X (x.map u) v ↔ FreeAt X x v := by
  let := (X.π.pt x).toRingHom.toAlgebra
  let := (X.π.pt (x.map u)).toRingHom.toAlgebra
  let g : A →ₐ[K] B := ⟨u, fun k => by
    change u ((X.π.pt x).toRingHom k) = (X.π.pt (x.map u)).toRingHom k
    rw [Scheme.pt.pt_map, Sp.toRingHom_map]
    rfl⟩
  have e : (x.map u).eval ∘ v = g ∘ (x.eval ∘ v) :=
    funext fun i => x.eval_map_of_reg u _ (hv i _)
  unfold FreeAt
  rw [e]
  exact ⟨.of_comp _,fun h => h.map' (f := g) hu⟩

private lemma height_bound [IsLocalRing A] [IsDomain A]
    (f : X ⟶ Y) (x : X.X.pt A)
    (v : Fin m → Y.X.Raw)
    (hv : ∀ i z, Y.X.RegAt z (v i))
    (h : FreeAt Y (f.hom.pt x) v) :
    ∃ y ∈ Set.range f.hom, (m : ℕ∞) ≤ Order.height y := by
  let u := algebraMap A (FractionRing A)
  let a := f.hom.pt (x.map u)
  have h' : FreeAt Y a v := by
    rw [show a = _ from Scheme.pt.pt_map _ _ _]
    exact (FreeAt_map_iff _ (IsFractionRing.injective A _) v hv).mpr h
  have e : FreeAt Y (Y.X.ptRes a.support) v := by
    apply (FreeAt_map_iff _ a.evalRes.injective v hv).mp
    simpa using h'
  refine ⟨a.support, ⟨_,rfl⟩, ?_⟩
  let := (Y.π.pt (Y.X.ptRes a.support)).toRingHom.toAlgebra
  rw [Y.π.height_eq_trdeg]
  unfold FreeAt at e
  exact (show (m : ℕ∞) = Cardinal.toENat (Cardinal.mk (Fin m)) by simp).le.trans
    (Cardinal.toENat.monotone' e.cardinalMk_le_trdeg)

private lemma dependent [Smooth X.π] (f : X ⟶ Y)
    {n : ℤ} (low : Low (Set.range f.hom) n) (hm : n < m)
    (x : X.X) (v : Fin m → Γ(Y.X, ⊤)) :
    letI := (X.π.pt (X.X.ptOs x)).toRingHom.toAlgebra
    ¬ AlgebraicIndependent K
      (fun i => f.hom.mapOs x (Y.X.germOs ⊤ _ trivial (v i))) := by
  intro h
  have := X.π.isDomain_os x
  suffices FreeAt Y (f.hom.pt (X.X.ptOs x)) (Y.X.toSpecΓ.spCoord ∘ v) by
    obtain ⟨y,hy,ht⟩ := height_bound f _ _ (fun _ _ => Y.X.toSpecΓ.regAt_spCoord ..) this
    obtain ⟨hn,l⟩ := low y hy
    have : m ≤ n.toNat := by exact_mod_cast ht.trans l
    omega
  have e : (f.hom.pt (X.X.ptOs x)).eval ∘ (Y.X.toSpecΓ.spCoord ∘ v) =
      (fun i => f.hom.mapOs x (Y.X.germOs ⊤ _ trivial (v i))) := by
    funext i
    simp only [Function.comp_apply, Scheme.pt.eval_pt, Scheme.pt.eval_ptOs,
      Scheme.Hom.rawMap_apply, Scheme.Hom.spCoord_toSpecΓ]
  unfold FreeAt
  rw [e, ← Scheme.pt.pt_comp, f.over]
  exact h

end

/-! ## Pullback vanishing -/

section

open Geo

variable [CharZero K] {X Y : SchFT K}

attribute [local irreducible] DiffSpace.sections

private lemma forms_zero [Smooth X.π] [IsAffine Y.X] (f : X ⟶ Y)
    {n m : ℤ} (low : Low (Set.range f.hom) n) (hm : n < m) :
    ((NΓ K).map f.op).f m = 0 := by
  -- As in Geo.Affine.LowStalk
  apply DiffSpace.sections_zero ((naiveSpaces K).map f)
  intro x
  let A := (LogFam.ofSFT _).obj X
  let B := (LogFam.ofSFT _).obj Y
  let g := (LogFam.ofSFT _).map f
  change (g.allows x).pieceMap m = 0
  obtain neg|pos := lt_or_ge m 0
  · have := (A.diff.stalk x).piece_subsingleton_neg neg
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  lift m to ℕ using pos
  let y := g.hom.hom x
  apply LinearMap.ext_on ((B.diff.stalk y).wedge_span
    (B.span_dx_of_strict (LogSch.unitsMap_strict Y.π y)
      (isAffineOpen_top Y.X) trivial))
  rintro _ ⟨v,hv,rfl⟩
  rw [LinearMap.zero_apply, Diff.Allows.pieceMap_wedge]
  choose a ha using fun i => hv (Set.mem_range_self i)
  have e : (g.allows x).omegaMap ∘ v =
      (A.diff.stalk x).dx ∘
        (fun i => f.hom.mapOs x (Y.X.germOs ⊤ _ trivial (a i))) := by
    funext i
    rw [Function.comp_apply, ← ha i, Function.comp_apply, Diff.Allows.omegaMap_dx]
    rfl
  rw [e]
  obtain ⟨b⟩ := A.exists_strict_basis (LogSch.unitsMap_strict X.π x) (X.π.smoothAt x)
  have := (A.diff.stalk x).piece_free b m
  have : IsDomain (A.total.X.𝒪.stalk x) := X.π.isDomain_os x
  let : Algebra K (A.total.X.𝒪.stalk x) :=
    (X.π.pt (X.X.ptOs x)).toRingHom.toAlgebra
  refine alternating (K := K) _ (A.diff.stalk x).dx_mul ?_ _ _ (dependent f low hm x a)
  intro z
  apply Diff.dx_const
  exact ⟨Sp.raw z (X.π x), (X.π.spCoord_apply z x)⟩

end

open Cell Geo ZArrow

attribute [local irreducible] Cx.Hom.H Geo.naive

variable [CharZero K]

private lemma act_zero' {X Y B : SchFT K} [Smooth X.π] [IsAffine Y.X]
    (u : X ⟶ℤ B) (v : B ⟶ Y)
    {n i : ℤ} (low : Low (Set.range v.hom) n) (hi : n < i) :
    (act (NΓ K) (ZArrow.comp u (FreeAbelianGroup.of v))).f i = 0 := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    rw [ZArrow.of_comp_of, act_of]
    exact forms_zero _ (fun y h => low y (Set.range_comp_subset_range u.hom v.hom h)) hi
  | neg _ h => rw [ZArrow.neg_comp, map_neg, Cx.neg_f, h, neg_zero]
  | add _ _ h k => rw [ZArrow.add_comp, map_add, Cx.add_f, h, k, add_zero]

private lemma pull_zero' {D A : Cell (SchFT K)} (f : D ⟶ A) (n : ℤ)
    (sm : ∀ i, Smooth (D.X i).π) (aff : ∀ j, IsAffine (A.X j).X)
    (low : ∀ i j, ∃ (B : SchFT K) (u : D.X i ⟶ℤ B) (v : B ⟶ A.X j),
      f.f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      Low (Set.range v.hom) (n - A.deg j - 1)) :
    (pull (NΓ K) f).f n = 0 := by
  ext x i q
  simp only [val_pull, AddMonoidHom.zero_apply, val_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : A.deg j + q = n
  · obtain ⟨B,u,v,e,l⟩ := low i j
    rw [e, act_zero' (i := q) u v l (by omega), AddMonoidHom.zero_apply]
  rw [x.supp j q h, map_zero]

public theorem ThinPull.assemblyStep : Comparison → ThinPull := by
  intro _ K _ _ s i D A f sm _ sma aff low
  apply pullB_zero_of_forms s f sma aff
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, pull_zero' f i sm aff low, AddMonoidHom.zero_apply, Cx.cl_zero]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton
