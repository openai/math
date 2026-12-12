module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.FiberComparison
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.GoodPairs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Finiteness.Descent
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

/-!
# Families over smaller fields

Tidy descent near one after qbar extension, followed by
comparison and its dual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory Polynomial AlgebraicGeometry Matrix

variable {A B : Type} [CommRing A] [CommRing B]
variable {K k : Type} [Field K] [Field k] {i : K →+* k}

variable {D : K[X]} {r : Loc D →+* Loc (D.map i)}

lemma Over.pushout (h : Over i r) :
    IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom (Loc.c D))
      (CommRingCat.ofHom (Loc.c (D.map i))) (CommRingCat.ofHom r) := by
  apply IsPushout.mk'
  · exact ConcreteCategory.hom_ext _ _ (fun a => (h.c a).symm)
  · intro T f g e₁ e₂
    apply CommRingCat.hom_ext
    refine Loc.ext (fun a => ConcreteCategory.congr_hom e₁ a) ?_
    rw [← h.u]
    exact ConcreteCategory.congr_hom e₂ (coord D)
  · intro T a b e
    have he : a.hom.comp i = b.hom.comp (Loc.c D) :=
      RingHom.ext fun _ => ConcreteCategory.congr_hom e _
    obtain ⟨u, uc, ux⟩ := (Loc.points (D.map i) a.hom (b.hom (coord D))).mp (by
      rw [eval₂_map, he]; exact Loc.eval_unit _)
    refine ⟨CommRingCat.ofHom u, CommRingCat.hom_ext uc, CommRingCat.hom_ext ?_⟩
    change u.comp r = b.hom
    rw [← uc] at he
    exact Loc.ext (fun x => by
      rw [RingHom.comp_apply, h.c]
      exact RingHom.congr_fun he x)
      (by rw [RingHom.comp_apply, h.u]; exact ux)

lemma Over.ff (h : Over i r) : r.FaithfullyFlat := by
  let ff := RingHom.toMorphismProperty RingHom.FaithfullyFlat.{0}
  have : ff.IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.FaithfullyFlat.isStableUnderBaseChange
  let := i.toAlgebra
  exact MorphismProperty.of_isPushout (P := ff) h.pushout.flip
    (show i.FaithfullyFlat from inferInstanceAs (Module.FaithfullyFlat K k))

open scoped TensorProduct

lemma finite_free_desc {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N]
    [IsPrincipalIdealRing A] [IsDomain A]
    {σ : A →+* B} (h : σ.FaithfullyFlat) {f : M → N} (hf : IsBC σ f)
    (fin : Module.Finite B N) (free : Module.Free B N) :
    Module.Finite A M ∧ Module.Free A M := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat A B := h
  obtain ⟨e, -⟩ := hf.exists_equiv rfl
  have : Module.Flat B (B ⊗[A] M) := Module.Flat.of_linearEquiv e
  have : Module.Finite B (B ⊗[A] M) := Module.Finite.equiv e.symm
  have : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  have : Module.Finite A M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  exact ⟨this, Module.free_of_finite_type_torsion_free'⟩

lemma descent_poly (i : K →+* qbar) {E : qbar[X]} (he : E.eval 1 ≠ 0) :
    ∃ D : K[X], D.eval 1 ≠ 0 ∧ E ∣ D.map i := by
  have := i.charZero
  have nz : E ≠ 0 := by rintro rfl; simp at he
  obtain ⟨p, hp, h⟩ := exists_dvd_map_of_isAlgebraic (R := ℚ) nz
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1
  rw [dvd_iff_isRoot] at hq
  rw [e, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, map_one (algebraMap ℚ qbar)] at h
  have cop : IsCoprime (X - C 1) E :=
    (irreducible_X_sub_C 1).coprime_iff_not_dvd.mpr (by rwa [dvd_iff_isRoot])
  refine ⟨q.map (algebraMap ℚ K), ?_, ?_⟩
  · rw [eval_map, ← map_one (algebraMap ℚ K), eval₂_at_apply]
    exact (_root_.map_ne_zero _).mpr hq
  · rw [Polynomial.map_map, Subsingleton.elim (i.comp _) (algebraMap ℚ qbar)]
    exact cop.symm.pow_right.dvd_of_dvd_mul_left h

/-- Universal regularity over well-compactified bases. -/
class Regularity : Prop where
  tidy {d : ℕ} (F : Family qbar d) : F.Good → Tidy F.cell

namespace Family

variable {d : ℕ}

section

variable [Regularity] [LogFam.EvalFacts]

lemma tidy_desc {F : Family K d} {Y : Family qbar d} {r : F.R →+* Y.R}
    (c : SFT.Cart (Sp.map r) Y.space F.space)
    (h : r.FaithfullyFlat) (g : Y.Good) : Tidy F.cell := by
  have t := Regularity.tidy Y g
  have := Loc.principal F.nonzero
  have := Loc.domain F.nonzero
  have hbc (j) := finite_free_desc h (flat_bc h.flat c j) (t.finite j) (t.free j)
  exact ⟨fun _ => F.smooth, fun j => (hbc j).1, fun j => (hbc j).2⟩

lemma tidy_near {i : K →+* qbar} {F : Family K d} {Y : Family qbar d}
    {r : F.R →+* Y.R}
    (c : SFT.Cart (Sp.map r) Y.space F.space)
    (hr : Over i r) (g : Y.Good) (hy : Y.Here 1) :
    ∃ G : Family K d, G.Restricts F ∧ G.Here 1 ∧ Tidy G.cell := by
  have hf : F.Here 1 := hr.here (by rwa [map_one])
  obtain ⟨D₀, hd₀, div⟩ := descent_poly i hy
  let D := F.D * D₀
  have hd : D.eval 1 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hf hd₀
  have nd : D ≠ 0 := fun e => hd (by rw [e, eval_zero])
  have ne : D.map i ≠ 0 := Polynomial.map_ne_zero nd

  obtain ⟨u, hu⟩ := Over.sub (show F.D ∣ D from dvd_mul_right ..)
  obtain ⟨v, hv⟩ := Over.sub (show Y.D ∣ D.map i from
    div.trans (Polynomial.map_dvd i (dvd_mul_left ..)))
  obtain ⟨s, hs⟩ := Over.of_dvd (dvd_refl (D.map i))
  refine ⟨F.changeBase u nd, restricts (F.pullback _ _) hu, hd, ?_⟩
  have eq : s.comp u = v.comp r := (hs.comp hu).unique (hv.comp hr)
  obtain ⟨c', -⟩ := cartLift (F.pullback u nd) (cartComp c (Y.pullback v ne)) eq
  exact tidy_desc (Y := Y.changeBase v ne) c' hs.ff (good_change (Y.pullback v ne) g)

end

section

variable [Geo.Comparison] {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {F : Family qbar d} {e : F.Frame m} {f : F.Frame n} {P : Pack m} {Q : Pack n}

open Module

lemma Reading.change_matrix (hp : F.Reading e P) (hq : F.Reading f Q) (ρ : F.R →+* ℂ) :
    let σ := ρ.comp (Loc.c F.D)
    let z := ρ F.u
    ∃ (R : Matrix n m ℚ) (S : Matrix m n ℚ),
      R * S = 1 ∧ S * R = 1 ∧
      (f.toMatrix e).map ρ * (P σ z).val = (Q σ z).val * R.map (algebraMap ℚ ℂ) := by
  dsimp only
  let x := Marked.Fiber.std F.cell ρ
  obtain ⟨a, ha, pa⟩ := hp.all.complex x
  obtain ⟨b, hb, pb⟩ := hq.all.complex x
  refine ⟨b.b.toMatrix a.b, a.b.toMatrix b.b,
    b.b.toMatrix_mul_toMatrix_flip _, a.b.toMatrix_mul_toMatrix_flip _, ?_⟩
  have eq := (Expresses.basis_iff b.d).mp
    (((Expresses.basis f e).mapₛₗ (spec x d)).congr ha hb)
  rw [eq, pa, pb, Matrix.mul_smul, Matrix.smul_mul, ← a.period_change b]
  rfl

lemma Reading.quot (hp : F.Reading e P) (hq : F.Reading f Q)
    (ht : F.Here 1) : Q.QuotientOf P := by
  refine ⟨F.D, ht, f.toMatrix e, fun ρ => ?_⟩
  obtain ⟨R, S, h, -, eq⟩ := hp.change_matrix hq ρ
  exact ⟨R, mulVec_surjective_iff_exists_right_inverse.mpr ⟨S, h⟩, eq⟩

lemma Reading.dual_quot (hp : F.Reading e P) (hq : F.Reading f Q)
    (ht : F.Here 1) : Q.dual.QuotientOf P.dual := by
  refine ⟨F.D, ht, (e.toMatrix f)ᵀ, fun ρ => ?_⟩
  obtain ⟨R, S, -, h, eq⟩ := hq.change_matrix hp ρ
  refine ⟨Rᵀ, mulVec_surjective_iff_exists_right_inverse.mpr ⟨Sᵀ, by rw [← transpose_mul, h, transpose_one]⟩,
    ?_⟩
  let p := P (ρ.comp (Loc.c F.D)) (ρ F.u)
  let q := Q (ρ.comp (Loc.c F.D)) (ρ F.u)
  change _ * (Groups.glDual p).val = (Groups.glDual q).val * _
  rw [Groups.glDual_val, Groups.glDual_val, transpose_map, transpose_map,
    ← transpose_mul, ← transpose_mul]
  congr 1
  change _ * q.val = p.val * _ at eq
  have := congrArg (fun M => (p⁻¹).val * (M * (q⁻¹).val)) eq
  rw [Matrix.mul_assoc _ q.val, Matrix.mul_assoc p.val,
    ← Matrix.mul_assoc (p⁻¹).val p.val] at this
  simpa using this

end

variable [Regularity] [LogFam.EvalFacts] [Geo.Comparison]

lemma compatible {O : Openings} {i : K →+* qbar} {F : Family K d} {Y : Family qbar d}
    {r : F.R →+* Y.R} (c : SFT.Cart (Sp.map r) Y.space F.space)
    (hr : Over i r)
    {m : Type} [DecidableEq m] [Fintype m] {e : Y.Frame m} {P : Pack m}
    (hm : Y.Marked O e P) :
    Compatible K i O F where
  neighborhood := by
    obtain ⟨G, h, ht, g⟩ := tidy_near c hr hm.good hm.here
    exact ⟨G, h, ht, g.framed⟩
  allowed G h ht _ _ _ f M hf := by
    obtain ⟨L, hL, htL, r', hr', ⟨c'⟩⟩ := h.align_one c hr ht hm.here
    obtain ⟨e', he'⟩ := hm.reading.restrict hL
    obtain ⟨f', hf'⟩ := hf.change_over c' hr'
    exact ⟨m, _, _, P, hm.pack, he'.quot hf' htL, he'.dual_quot hf' htL⟩

end Family

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
