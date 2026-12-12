module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.FieldTheory.NormalizedTrace

/-!
# Line bundle cohomology under finite surjections

For a finite surjection to an integral normal scheme over ℚ, pullback is injective
on cohomology with coefficients in a line bundle.
Proof: direct image and field trace splitting.
-/

public section

namespace OAI.NumberTheory.Transcendence.LineBundle

open AlgebraicGeometry CategoryTheory Topology Filter

open IsLocalRing in
private theorem exists_trace
    {K B : Type} [Field K] [CharZero K] [CommRing B] [IsLocalRing B]
    (i : K →+* B) (hi : i.QuasiFinite) :
    ∃ t : B →+ K, (∀ x, t (i x) = x) ∧ (∀ x b, t (i x * b) = x * t b) ∧
      ∀ (R : Type) [CommRing R] (_ : ℚ →+* R) (r : R →+* K) (b : B),
        (i.comp r).IsIntegralElem b → r.IsIntegralElem (t b) := by
  let E := ResidueField B
  let π : B →+* E := residue B
  let : Algebra K E := (π.comp i).toAlgebra
  have : Algebra.QuasiFinite K E :=
    (RingHom.QuasiFinite.of_finite (f := π) (.of_surjective π (residue_surjective (R := B)))).comp hi
  have : Module.Finite K E := Module.Finite.of_quasiFinite
  refine ⟨(Algebra.normalizedTrace K E).toAddMonoidHom.comp π.toAddMonoidHom,
    fun x => Algebra.normalizedTrace_algebraMap_apply_eq_self K E x, ?_, ?_⟩
  · intro x b
    change Algebra.normalizedTrace K E (π _) = _
    rw [map_mul]
    exact map_smul (Algebra.normalizedTrace K E) x (π b)
  intro R _ q r b hb
  let := r.toAlgebra
  let := ((algebraMap K E).comp r).toAlgebra
  have : IsScalarTower R K E := .of_algebraMap_eq' rfl
  have hb' : _root_.IsIntegral R (π b) := hb.map π
  change _root_.IsIntegral R ((Algebra.normalizedTrace K E) (π b))
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul]
  refine IsIntegral.mul ?_ (Algebra.isIntegral_trace hb')
  have e : (Module.finrank K E : K)⁻¹ =
      algebraMap R K (q (Module.finrank K E : ℚ)⁻¹) := by
    rw [← RingHom.comp_apply, map_inv₀, map_natCast]
  rw [e]
  exact isIntegral_algebraMap


variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
local notation "η" => genericPoint Y

private noncomputable def genMap (y : Y) : Y.Os y →+* Y.Os η :=
  algebraMap (Y.presheaf.stalk y) Y.functionField

private lemma germ_genMap {U : Y.Opens} {y : Y} (hy : y ∈ U) (hη : η ∈ U)
    (s : Γ(Y, U)) :
    genMap y (Y.germOs U y hy s) = Y.germOs U η hη s := by
  have : Nonempty U := ⟨⟨_,hy⟩⟩
  exact Y.algebraMap_germ_eq_germToFunctionField hy s

private lemma η_spec (y : Y) : η ⤳ y :=
  (genericPoint_spec Y).specializes trivial

private lemma reg_genMap {y : Y} {s : Y.Raw} (hs : Y.RegAt y s) :
    genMap y (s y) = s η := by
  obtain ⟨U,hy,t,ht⟩ := hs
  have hη : η ∈ U := (η_spec y).mem_open U.isOpen hy
  rw [ht _ hy, ht _ hη, germ_genMap hy hη]

private lemma exists_regular_genMap (y : Y) [IsIntegrallyClosed (Y.Os y)] (b : Y.Os η)
    (hb : (genMap y).IsIntegralElem b) :
    ∃ s : Y.Raw, Y.RegAt y s ∧ s η = b := by
  have : IsIntegrallyClosed (Y.presheaf.stalk y) :=
    inferInstanceAs (IsIntegrallyClosed (Y.Os y))
  let b' : Y.functionField := b
  have hh : _root_.IsIntegral (Y.presheaf.stalk y) b' := hb
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hh
  obtain ⟨s,hs,e⟩ := Y.exists_regAt (x := y) c
  refine ⟨s,hs,?_⟩
  rw [← reg_genMap hs, e]
  exact hc

omit [AlgebraicGeometry.IsIntegral Y] in
private lemma quasiFinite_mapOs' (f : X ⟶ Y) [IsFinite f] (x : X) (y : Y) (e : f x = y) :
    (f.mapOs' x y e).QuasiFinite := by
  subst y
  exact f.quasiFiniteAt x

private lemma integral_germ (f : X ⟶ Y) [IsFinite f]
    {U : Y.Opens} (hU : IsAffineOpen U) (x : X) (e : f x = η) (y : Y) (hy : y ∈ U)
    (s : X.Raw) (hs : X.RegOn (f ⁻¹ᵁ U) s) :
    ((f.mapOs' x _ e).comp (genMap y)).IsIntegralElem (s x) := by
  have hη : η ∈ U := (η_spec y).mem_open U.isOpen hy
  have hx : x ∈ f ⁻¹ᵁ U := show f x ∈ U from e.symm ▸ hη
  apply RingHom.IsIntegralElem.of_comp (f := Y.germOs U y hy)
  have comm : ((f.mapOs' x _ e).comp (genMap y)).comp (Y.germOs U y hy) =
      (X.germOs _ x hx).comp (f.app U).hom := by
    ext v
    rw [RingHom.comp_apply, RingHom.comp_apply, germ_genMap hy hη, f.mapOs'_germOs]
    rfl
  rw [comm, ← hs.germOs_sectionOf x hx]
  exact ((f.finite_app _ hU).to_isIntegral _).map _

private lemma trace_regular (q : ∀ y : Y, ℚ →+* Y.Os y)
    [∀ y : Y, IsIntegrallyClosed (Y.Os y)] (f : X ⟶ Y) [IsFinite f]
    (x : X) (e : f x = η) :
    ∃ t : X.Os x →+ Y.Os η, (∀ a, t (f.mapOs' x _ e a) = a) ∧
      (∀ a b, t (f.mapOs' x _ e a * b) = a * t b) ∧
      ∀ (U : Y.Opens), IsAffineOpen U → ∀ y ∈ U, ∀ s : X.Raw, X.RegOn (f ⁻¹ᵁ U) s →
        ∃ v : Y.Raw, Y.RegAt y v ∧ v η = t (s x) := by
  let qη : ℚ →+* Y.functionField := q η
  have : CharZero Y.functionField := charZero_of_injective_ringHom qη.injective
  obtain ⟨t,h₁,h₂,ht⟩ := exists_trace (K := Y.functionField)
    (B := X.Os x) (f.mapOs' x _ e) (quasiFinite_mapOs' f x _ e)
  refine ⟨t,h₁,h₂, fun U hU y hy s hs => exists_regular_genMap y _ ?_⟩
  exact ht _ (q y) (genMap y) (s x) (integral_germ f hU x e y hy s hs)

/-- Extend a generic-point splitting if it preserves regularity. -/
theorem liftSplitting {Z : Type} [TopologicalSpace Z] {z : Z} (hz : ∀ y, z ⤳ y)
    {R : RingSh (TopSite Z)} {M N : ModSh.{0,0} R} (u : N.Hom M)
    (sep : ∀ y s t, N.RegAt y s → N.RegAt y t → s z = t z → s y = t y)
    (g : M z →ₗ[R z] N z) (hg : ∀ b, g (u z b) = b)
    (reg : ∀ y s, M.RegAt y s → ∃ t, N.RegAt y t ∧ t z = g (s z)) :
    ∃ r : M.Hom N, ∀ y b, r y (u y b) = b := by
  have lift : ∀ y (b : M y), ∃ c : N y,
      ∀ s t, M.RegAt y s → N.RegAt y t → t z = g (s z) → s y = b → c = t y := by
    intro y b
    obtain ⟨s,hs,rfl⟩ := M.exists_regAt b
    obtain ⟨t,ht,e⟩ := reg y s hs
    refine ⟨t y, fun s' t' hs' ht' e' h => sep y t t' ht ht' ?_⟩
    have H : s' z = s z := ((hs'.eventuallyEq hs h).filter_mono (hz y)).self_of_nhds
    rw [e, e', H]
  choose f hf using lift
  have spec : ∀ {y s t}, M.RegAt y s → N.RegAt y t → t z = g (s z) → f y (s y) = t y :=
    fun {y s t} hs ht e => hf y _ s t hs ht e rfl
  have hadd : ∀ y a b, f y (a + b) = f y a + f y b := by
    intro y a b
    obtain ⟨s,hs,rfl⟩ := M.exists_regAt a
    obtain ⟨s',hs',rfl⟩ := M.exists_regAt b
    obtain ⟨t,ht,e⟩ := reg y s hs
    obtain ⟨t',ht',e'⟩ := reg y s' hs'
    rw [spec hs ht e, spec hs' ht' e']
    exact spec (hs.add hs') (ht.add ht') (by rw [Pi.add_apply, e, e', Pi.add_apply, map_add])
  have hsmul : ∀ y (a : R y) b, f y (a • b) = a • f y b := by
    intro y a b
    obtain ⟨v,hv,rfl⟩ := R.exists_regAt a
    obtain ⟨s,hs,rfl⟩ := M.exists_regAt b
    obtain ⟨t,ht,e⟩ := reg y s hs
    rw [spec hs ht e]
    exact spec (hv.smul hs) (hv.smul ht) (by rw [Pi.smul_apply', e, Pi.smul_apply', map_smul])
  have good : Sheets.Map M.sheets N.sheets f := by
    apply Sheets.map_of_regAt
    intro y s hs
    obtain ⟨t,ht,e⟩ := reg y s hs
    apply ht.congr
    filter_upwards [hs.eventually, ht.eventually] with y' hy hy'
    exact (spec hy hy' e).symm
  refine ⟨⟨fun y => { toFun := f y, map_add' := hadd y, map_smul' := hsmul y }, good⟩,
    fun y b => ?_⟩
  obtain ⟨s,hs,rfl⟩ := N.exists_regAt b
  exact spec (u.regAt hs) hs (hg _).symm

private lemma generic_sep (L : Y.Line) (y : Y) (s t : Y.Raw)
    (hs : L.RegAt y s) (ht : L.RegAt y t) (e : s η = t η) : s y = t y := by
  obtain ⟨u,hu⟩ := L.exists_frame y
  have inj : Function.Injective (genMap y) :=
    IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  apply (LineBundle.isUnit_apply u⁻¹ y).mul_right_inj.mp
  apply inj
  refine (reg_genMap (hu.frame_iff'.mp hs)).trans (Eq.trans ?_ (reg_genMap (hu.frame_iff'.mp ht)).symm)
  exact congrArg (fun z => (u⁻¹).val η * z) e

lemma split_finite [∀ y : Y, IsIntegrallyClosed (Y.Os y)] (q : ∀ y : Y, ℚ →+* Y.Os y)
    (f : X ⟶ Y) [IsFinite f] [Surjective f] (L : Y.Line)
    {M : ModSh.{0,0} Y.𝒪}
    (p : ModSh.Map f.map𝒪 M (f.lineMap L).toMod)
    (i : L.toMod.Hom M)
    (comm : ∀ x a, p x (i (f x) a) = f.mapOs x a) :
    ∃ r : M.Hom L.toMod, ∀ y b, r y (i y b) = b := by
  obtain ⟨x,e⟩ := f.surjective η
  obtain ⟨t,h₁,h₂,ht⟩ := trace_regular q f x e
  have comm' : ∀ (y : Y) (e : f x = y) (a : L.toMod y),
      p.stalk' x y e (i y a) = f.mapOs' x y e a := by
    rintro _ rfl a
    exact comm x a
  let g : M η →ₗ[Y.𝒪 η] L.toMod η :=
    { toFun := fun b => t (p.stalk' x η e b)
      map_add' := fun _ _ => by rw [map_add, map_add]
      map_smul' := fun a b => by
        rw [LinearMap.map_smulₛₗ]
        have E : f.map𝒪.stalk' x η e a = f.mapOs' x η e a := by rw [f.map𝒪_stalk']
        rw [E]
        exact h₂ _ _ }
  have hg : ∀ b, g (i η b) = b := by
    intro b
    change t (p.stalk' x η e (i η b)) = b
    rw [comm', h₁]
  apply liftSplitting η_spec i (generic_sep L) g hg
  intro y s hs
  -- affine neighborhood trivializing L
  obtain ⟨u,hu⟩ := L.exists_frame y
  obtain ⟨V,hV,hy,h⟩ := mem_nhds_iff.mp (hs.eventually.and hu.eventually)
  obtain ⟨U,hU,hy',h'⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V,hy⟩) h
  have H : ∀ z ∈ U, M.RegAt z s ∧ L.RegAt z u := fun _ hz => hV (h' hz)
  let S : X.Raw := p.rawMap s
  let v := Units.map f.rawMap.toMonoidHom u
  have hS : (f.lineMap L).RegOn (f ⁻¹ᵁ U) S :=
    fun _ hz => p.regAt (H _ hz).1
  have hv : (f.lineMap L).RegOn (f ⁻¹ᵁ U) v.val :=
    RegOn.pull f (show L.RegOn U u from fun _ hz => (H _ hz).2)
  obtain ⟨w,hw,ew⟩ := ht U hU y hy' _ (hv.frame_iff'.mp hS)
  refine ⟨@HMul.hMul Y.Raw Y.Raw Y.Raw inferInstance w u.val, hu.left_mul' hw, ?_⟩
  change @HMul.hMul (Y.Os η) (Y.Os η) (Y.Os η) inferInstance
    (w η) (u.val η) = t (p.stalk' x η e (s η))
  have eS : S x = p.stalk' x η e (s η) := p.rawMap_apply' s x η e
  rw [ew, mul_comm, ← h₂, ← eS]
  have ev : v.val x = f.mapOs' x η e (u.val η) := f.rawMap_apply' _ _ _ e
  have E : v.val * (↑v⁻¹ * S) = S := Units.mul_inv_cancel_left v _
  rw [← ev]
  exact congrArg t (congrFun E x)

/-- Under a finite surjection to a normal integral scheme over ℚ, line-bundle cohomology
pulls back injectively. -/
theorem injective_H_finite [∀ y : Y, IsIntegrallyClosed (Y.Os y)] (q : ∀ y : Y, ℚ →+* Y.Os y)
    (f : X ⟶ Y) [IsFinite f] [Surjective f] (L : Y.Line) (n : ℤ) :
    Function.Injective ((f.map𝒪.mapLine L).H n) := by
  let p := f.map𝒪.counitMod (f.map𝒪.lineMap L).toMod
  have hp : p.IsPush := f.map𝒪.isPush_counitMod _
  let i := hp.lift (f.map𝒪.mapLine L)
  obtain ⟨r,hr⟩ := split_finite q f L p i (hp.lift_apply _)
  have e : r.comp i = ModSh.Hom.id _ := by
    exact ModSh.Hom.ext (funext fun y => LinearMap.ext (hr y))
  have h : p.precomp i = f.map𝒪.mapLine L := by
    exact ModSh.Map.ext (funext fun x => LinearMap.ext (hp.lift_apply _ x))
  rw [← h, ModSh.Map.precomp_H]
  have hi : Function.LeftInverse (r.H n) (i.H n) := by
    intro b
    rw [← AddMonoidHom.comp_apply, ← ModSh.Hom.comp_H, e, ModSh.Hom.id_H]
    rfl
  exact (hp.bijective_H_affine (LineBundle.qc _) n).1.comp hi.injective

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open CategoryTheory Limits

variable (K : Type) [Field K] (ι : Type)
local notation "S" => Spec (CommRingCat.of K)
local notation "P" => S ⨯ PSpace ι

private lemma normal_stalk {X : Scheme.{0}} (x : X) (U : X.Opens)
    (hU : IsAffineOpen U) (hx : x ∈ U)
    {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (e : A ≃+* Γ(X, U)) :
    IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x) := by
  -- as in Geo/Scheme/Normalize
  have : IsDomain Γ(X,U) := e.isDomain_iff.mp inferInstance
  have : IsIntegrallyClosed Γ(X,U) := IsIntegrallyClosed.of_equiv e
  let y : U := ⟨x,hx⟩
  let : Algebra Γ(X,U) (X.Os x) := X.presheaf.algebra_section_stalk y
  let p := (hU.primeIdealOf y).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hU.isLocalization_stalk y
  exact ⟨IsLocalization.isDomain_of_atPrime _ p,
    isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors⟩

lemma normal_prod_field (x : ↥(P)) :
    IsDomain ((P).Os x) ∧ IsIntegrallyClosed ((P).Os x) := by
  obtain ⟨i,hi⟩ := exists_mem_relChart S x
  exact normal_stalk x _ (isAffineOpen_relChart S i) hi
    (A := MvPolynomial _ K) (relChartSpecEquiv (CommRingCat.of K) i)

lemma isIntegral_prod_field [Nonempty ι] : AlgebraicGeometry.IsIntegral (P) := by
  have (x : ↥(P)) : IsDomain ((P).presheaf.stalk x) :=
    (normal_prod_field K ι x).1
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨inferInstance, isReduced_of_isReduced_stalk _⟩

end AlgebraicGeometry.PSpace
