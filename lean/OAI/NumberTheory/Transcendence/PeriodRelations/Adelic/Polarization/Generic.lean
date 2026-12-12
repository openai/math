module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Graded
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.FiberComparison
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Evaluation
public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import Mathlib.Algebra.AlgebraicCard

/-!
# Polarization at transcendental parameter
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
open Polynomial
variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

lemma fractions (inj : Function.Injective ρ) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : Algebra F.R L) (_ : IsFractionRing F.R L),
      (algebraMap L ℂ).comp (algebraMap F.R L) = ρ := by
  have := Loc.domain F.nonzero
  let f := (IsFractionRing.lift (K := FractionRing F.R) inj).toRatAlgHom
  let L := f.fieldRange
  let g : FractionRing F.R ≃ₐ[ℚ] L := AlgEquiv.ofInjectiveField f
  let := (g.toAlgHom.toRingHom.comp (algebraMap F.R _)).toAlgebra
  let e : FractionRing F.R ≃ₐ[F.R] L := { g with commutes' := fun _ => rfl }
  exact ⟨L, inferInstance, IsFractionRing.of_algEquiv e,
    RingHom.ext (IsFractionRing.lift_algebraMap (K := FractionRing F.R) inj)⟩

open IntermediateField

lemma align {z : ℂ} (hz : Transcendental ℚ z) (s : qbar →+* ℂ) :
    ∃ σ : GalC, Fixes σ ℚ⟮z⟯ ∧ σ z = z ∧
      σ.toRingHom.comp (algebraMap qbar ℂ) = s := by
  obtain ⟨α,hα⟩ := Fields.exists_extend s.toRatAlgHom (Or.inl (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  have hy : Transcendental ℚ (α.symm z) :=
    hz.ringHom_of_comp_eq (RingHom.id ℚ) α.symm.toAlgHom.toRingHom
      Function.surjective_id α.symm.injective (Subsingleton.elim ..)
  obtain ⟨β,hβ⟩ := Fields.exists_auto_transcendental (hz.extendScalars qbar) (hy.extendScalars qbar)
  let σ := (β.restrictScalars ℚ).trans α
  have e : σ z = z := (congrArg α hβ).trans (α.apply_symm_apply _)
  have h : σ.toAlgHom.comp ℚ⟮z⟯.val = ℚ⟮z⟯.val :=
    adjoin_algHom_ext ℚ (by rintro _ rfl; exact e)
  exact ⟨σ.toRingEquiv, fun x ↦ DFunLike.congr_fun h x,
    e, RingHom.ext fun x ↦ (congrArg α (β.commutes x)).trans (hα x)⟩

lemma algFrac (K L : IntermediateField ℚ ℂ) [Algebra F.R L] [IsFractionRing F.R L]
    [Algebra K L] [IsScalarTower ℚ K L]
    (hx : ∃ x : K, algebraMap K L x = algebraMap F.R L F.u) :
    Algebra.IsAlgebraic K L := by
  let f := algebraMap F.R L
  let g := f.comp (Loc.c F.D)
  have pol (p : qbar[X]) : IsAlgebraic K (f (Loc.pol F.D p)) := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Loc.pol_C]
      exact ((Algebra.IsAlgebraic.isAlgebraic a).algHom g.toRatAlgHom).tower_top K
    | add _ _ hp hq =>
      rw [map_add, map_add]
      exact hp.add hq
    | monomial i a h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact h.mul (hx.choose_spec ▸ isAlgebraic_algebraMap _)
  have alg (x : F.R) : IsAlgebraic K (f x) := by
    obtain ⟨⟨a,b⟩,hx⟩ := IsLocalization.surj (Submonoid.powers F.D) x
    have e : f x = f (Loc.pol F.D a) / f (Loc.pol F.D b) := by
      rw [eq_div_iff ((IsLocalization.map_units _ b).map f).ne_zero, ← map_mul, hx]
    rw [e, div_eq_mul_inv]
    exact (pol a).mul (pol b).inv
  constructor
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective F.R x
  rw [div_eq_mul_inv]
  exact (alg a).mul (alg b).inv

lemma count_R (F : Family qbar d) : Countable F.R := by
  -- cf Detector/Specialize
  have : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ hz => mem_algebraicClosure_iff.mp hz)
  have : Countable qbar[X] := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  exact (IsLocalization.mk'_surjective (Submonoid.powers F.D)).countable

lemma hasPoints (F : Family qbar d) : Stripe.HasPoints F.R := by
  intro I hi
  obtain ⟨m,hm,e⟩ := I.exists_le_maximal hi
  let := Ideal.Quotient.field m
  have : Module.Finite qbar (F.R ⧸ m) := by
    rw [← RingHom.finite_algebraMap, RingHom.finite_iff_finiteType_of_isJacobsonRing,
      RingHom.finiteType_algebraMap]
    infer_instance
  have aux (L : Type) [Field L] [Algebra qbar L] [Module.Finite qbar L] :
      Nonempty (L →ₐ[qbar] ℂ) := ⟨IsAlgClosed.lift⟩
  obtain ⟨g⟩ := aux (F.R ⧸ m)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk m), fun x hx ↦ ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (e hx), map_zero]

lemma transc (F : Family qbar d) (s : qbar →+* ℂ)
    {z : ℂ} (hz : Transcendental ℚ z) :
    ∃ ρ : F.R →+* ℂ, Function.Injective ρ ∧ Eval F.D s z ρ := by
  let := s.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := qbar) (A := ℂ) (Subsingleton.elim ..)
  let f := eval₂RingHom s z
  have hi : Function.Injective f := transcendental_iff_injective.mp (hz.extendScalars qbar)
  have un : IsUnit (f F.D) := ((map_ne_zero_iff f hi).mpr F.nonzero).isUnit
  let ρ : F.R →+* ℂ := IsLocalization.Away.lift F.D un
  have eq (p) : ρ (Loc.pol F.D p) = f p := IsLocalization.Away.lift_eq ..
  refine ⟨ρ, (IsLocalization.lift_injective_iff _).mpr (fun _ _ =>
    (Loc.injective F.nonzero).eq_iff.trans hi.eq_iff.symm),
    RingHom.ext (fun x ↦ ?_), (eq X).trans (eval₂_X ..)⟩
  simpa [Loc.pol_C,f] using eq (C x)

lemma exists_fiber (h : F.Framed) (e : F.Frame n) (a : ℤ) (ρ : F.R →+* ℂ) :
    ∃ A, Fiber e a ρ A := by
  obtain ⟨P,hP⟩ := h.reading e
  obtain ⟨r,eq,_⟩ := hP ℂ ρ _ (F.space.cart _) (.id _)
  exact ⟨_,_,F.space.cart _,r,eq,rfl⟩

variable [ArchTateTheory]

lemma Fiber.mhs (h : Fiber e a ρ A) : A.IsMHS id := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact sky_mhs ..

lemma reach {L : Type} [Field L] {u : F.R →+* L} {s : L →+* ℂ} (x : Marked.Fiber F.cell u)
    {r : x.cell.Frames s d n} (e0 : ∀ i, spec x d (e i) = r.d i)
    {D} (v : Valid w (sky r a) D)
    (y : Marked.Fiber F.cell (s.comp u)) :
    ∀ b : y.cell.Frames (RingHom.id _) d n,
      (∀ i, spec y d (e i) = b.d i) → Valid w (sky b a) D := by
  let z := x.lift y s rfl
  rw [← show x.comp z = y from x.comp'_lift y s rfl]
  intro b hb
  refine v.cart z.cart rfl b (fun i ↦ ?_)
  rw [← e0, ← spec_comp, hb]

lemma Fiber.revalid {B : Sky n} (h : Fiber e a ρ A) (g : Fiber e a ρ B)
    {D} (v : Valid w A D) : Valid w B D := by
  obtain ⟨Y,c,r,er,rfl⟩ := h
  obtain ⟨Z,d,b,eb,rfl⟩ := g
  exact reach (singleFiber c) er v (singleFiber d) b eb

variable [HodgePolar] [Marked.GenericSources]

lemma Fiber.weight_eq {B : Sky n} (h : Fiber e a ρ A) (g : Fiber e a ρ B) (w : ℤ) :
    weight A w = weight B w := by
  obtain ⟨D,v⟩ : ∃ D, Valid w A D := by
    obtain ⟨Y,c,r,er,rfl⟩ := h
    obtain ⟨D,_,v⟩ := sky_valid r .top a w
    exact ⟨D,v⟩
  exact v.view_eq.symm.trans (h.revalid g v).view_eq

variable [Spread.BasicFacts.{0}]

lemma generic (h : F.Framed) (e : F.Frame n) (a w : ℤ)
    {z : ℂ} (hz : Transcendental ℚ z) :
    ∃ (S : Stripe F.R n) (G : Stripe F.R (n ⊕ n)),
      ∀ ρ A, Fiber e a ρ A → ρ F.u = z →
        S.val ρ = weight A w ∧ Valid w A (G.val ρ) := by
  -- Fraction field at z
  obtain ⟨ρ₀,inj,e₀⟩ := transc F (algebraMap qbar ℂ) hz
  obtain ⟨L,_,_,eL⟩ := fractions inj
  let u := algebraMap F.R L
  let K := ℚ⟮z⟯
  have uz : algebraMap L ℂ (u F.u) = z := (RingHom.congr_fun eL _).trans e₀.2
  have kl : K ≤ L := adjoin_simple_le_iff.mpr (uz ▸ (u F.u).property)
  let := (inclusion kl).toRingHom.toAlgebra
  have : IsScalarTower K L ℂ := .of_algebraMap_eq fun _ ↦ rfl
  have := algFrac K L (F := F) ⟨⟨z,mem_adjoin_simple_self ℚ z⟩,Subtype.ext uz.symm⟩
  -- cohomology
  let c := F.space.cart (Sp.map u)
  obtain ⟨P,hP⟩ := h.reading e
  obtain ⟨r₀,er₀,_⟩ := hP L u _ c (algebraMap L ℂ)
  obtain ⟨D,hD,v⟩ := simultaneous (K := K) r₀.d a w
  -- Extend both
  have := Loc.domain F.nonzero
  have := Loc.principal F.nonzero
  obtain ⟨G,eG⟩ := Stripe.extend ρ₀ L eL hD
  obtain ⟨S,eS⟩ := Stripe.extend ρ₀ L eL (view_defined hD)
  refine ⟨S,G,fun ρ A hA hρ ↦ ?_⟩
  -- Same stripes work for all ρ
  obtain ⟨σ,hσ,ez,eσ⟩ := align hz (ρ.comp (algebraMap qbar _))
  let s := σ.toRingHom.comp (algebraMap L ℂ)
  have eq : σ.toRingHom.comp ρ₀ = ρ := by
    apply Loc.ext
    · exact RingHom.congr_fun ((RingHom.comp_assoc ..).trans
        ((congrArg (σ.toRingHom.comp ·) e₀.1).trans eσ))
    · exact ((congrArg σ e₀.2).trans ez).trans hρ.symm
  rw [← eq, ← G.val_twist, ← S.val_twist, eG, eS, twistSub_view]
  suffices valid : Valid w A (twistSub σ D) from ⟨valid.view_eq,valid⟩
  obtain ⟨r,er,_⟩ := hP L u _ c s
  rw [← show s.comp u = ρ from by unfold s; rwa [RingHom.comp_assoc, eL]] at hA
  obtain ⟨_,b,t,et,rfl⟩ := hA
  exact reach (singleFiber c) er (v σ hσ r (DFunLike.ext _ _ fun i ↦ (er i).symm.trans (er₀ i)))
    (singleFiber b) t et

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
