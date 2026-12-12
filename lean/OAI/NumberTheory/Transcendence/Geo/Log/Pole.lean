module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.GenTray
public import OAI.NumberTheory.Transcendence.Geo.Log.RawForms
import OAI.NumberTheory.Transcendence.Deep.CDGA.Graded
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Pole test for vector bundles

A section of a vector bundle on an integral scheme is determined by its
germ at the generic point. In the locally Noetherian normal case,
the only obstructions to extending are at discrete valuation rings
among the stalks. Also apply to differential forms.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace AlgebraicGeometry.Scheme

universe u
variable (X : Scheme.{u}) {x y z : X}

/-- Mathlib's `stalkSpecializes` in our notation. -/
def generizationOs (h : y ⤳ x) : X.Os x →+* X.Os y :=
  (X.presheaf.stalkSpecializes h).hom

lemma ptOs_map_generizationOs (h : y ⤳ x) :
    (X.ptOs x).map (X.generizationOs h) = X.ptOs y := by
  apply pt.ext
  exact SpecMap_stalkSpecializes_fromSpecStalk h

lemma generizationOs_refl (r : X.Os x) :
    X.generizationOs (specializes_refl x) r = r := by
  suffices X.generizationOs (specializes_refl x) = RingHom.id (X.Os x) by rw [this]; rfl
  apply ptOs_map_injective x
  rw [ptOs_map_generizationOs, pt.map_id]

lemma generizationOs_trans (h : y ⤳ x) (k : z ⤳ y) (r : X.Os x) :
    X.generizationOs (k.trans h) r = X.generizationOs k (X.generizationOs h r) := by
  suffices X.generizationOs (k.trans h) =
      (X.generizationOs k).comp (X.generizationOs h) by rw [this]; rfl
  apply ptOs_map_injective x
  rw [← pt.map_map, ptOs_map_generizationOs, ptOs_map_generizationOs, ptOs_map_generizationOs]

variable {X} in
lemma RegAt.generizationOs {r : X.Raw} (hr : X.RegAt x r) (h : y ⤳ x) :
    X.generizationOs h (r x) = r y := by
  obtain ⟨U, hx, f, hf⟩ := hr
  rw [hf x hx, hf y (h.mem_open U.isOpen hx)]
  exact X.presheaf.germ_stalkSpecializes_apply hx h f

lemma exists_generizationOs_prime (P : Ideal (X.Os x)) [P.IsPrime] :
    ∃ (y : X) (h : y ⤳ x), letI := (X.generizationOs h).toAlgebra
      IsLocalization.AtPrime (X.Os y) P := by
  let A := Localization.AtPrime P
  let j := algebraMap (X.Os x) A
  let w := (X.ptOs x).map j
  let y := w.support
  have h : y ⤳ x := (pt.support_ptOs x) ▸ (X.ptOs x).specializes_support_map j
  refine ⟨y, h, ?_⟩
  let g := X.generizationOs h
  let e : X.Os y →+* A := w.evalOs
  have he : e.comp g = j := by
    apply ptOs_map_injective x
    dsimp only [g]
    rw [← pt.map_map, ptOs_map_generizationOs]
    exact w.ptOs_map_evalOs
  have e_g (r) : e (g r) = j r := DFunLike.congr_fun he _
  have hu (r : P.primeCompl) : IsUnit (g r) := by
    rw [← isUnit_map_iff e, e_g]
    exact IsLocalization.map_units A r
  let k : A →+* X.Os y := IsLocalization.lift hu
  have hk : k.comp j = g := RingHom.ext fun r => IsLocalization.lift_eq hu r
  have ek : k.comp e = RingHom.id _ := by
    apply ptOs_map_injective y
    rw [pt.map_id, ← pt.map_map,
      show (X.ptOs y).map e = (X.ptOs x).map j from w.ptOs_map_evalOs, pt.map_map, hk]
    exact X.ptOs_map_generizationOs h
  have hke : Function.LeftInverse k e := fun r => DFunLike.congr_fun ek r
  let := g.toAlgebra
  refine ⟨⟨hu, fun r => ?_, fun {a b} h' => IsLocalization.exists_of_eq (S := A) ?_⟩⟩
  · obtain ⟨p, hp⟩ := IsLocalization.surj P.primeCompl (e r)
    refine ⟨p, hke.injective ?_⟩
    change e (r * g p.2) = e (g p.1)
    rw [map_mul, e_g, e_g]; exact hp
  · change j a = j b
    rw [← e_g, ← e_g]
    exact congrArg e h'

lemma genericSpecializes [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (genericPoint_spec X).specializes trivial

variable [IsIntegral X]

instance (x : X) : IsDomain (X.Os x) :=
  inferInstanceAs (IsDomain (X.presheaf.stalk x))

/-- The generic stalk is a field. Use as a local instance. -/
@[implicit_reducible]
def fieldGeneric : Field (X.Os (genericPoint X)) :=
  inferInstanceAs (Field X.functionField)

lemma genericFraction (x : X) :
    letI := (X.generizationOs (X.genericSpecializes x)).toAlgebra
    IsFractionRing (X.Os x) (X.Os (genericPoint X)) :=
  inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)

lemma generizationOs_injective (h : y ⤳ x) : Function.Injective (X.generizationOs h) := by
  let := (X.generizationOs (X.genericSpecializes x)).toAlgebra
  have := X.genericFraction x
  intro a b e
  apply IsFractionRing.injective (X.Os x) (X.Os (genericPoint X))
  change X.generizationOs _ a = X.generizationOs _ b
  rw [X.generizationOs_trans h (X.genericSpecializes y),
    X.generizationOs_trans h (X.genericSpecializes y), e]

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence

section Normal

open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsLocalization

universe s

/-- A Noetherian normal domain is the intersection of those prime localizations
that are DVRs. -/
lemma exists_dvr_pole (f : K) (hf : ¬ IsInteger R f) :
    ∃ (P : Ideal R) (_ : P.IsPrime),
      (∀ r : R, IsInteger R (r • f) → r ∈ P) ∧
      ∀ (S : Type s) [CommRing S] [IsDomain S] [IsLocalRing S]
        [Algebra R S] [IsLocalization.AtPrime S P], IsDiscreteValuationRing S := by
  let j := algebraMap R K
  let A := LinearMap.range (Algebra.linearMap R K)
  have den (g : K) (r : R) :
      r ∈ (⊥ : Submodule R (K ⧸ A)).colon {A.mkQ g} ↔ IsInteger R (r • g) := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
    exact Submodule.Quotient.mk_eq_zero A
  obtain ⟨P, hP, hfP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (A.mkQ f)
    (mt (Submodule.Quotient.mk_eq_zero A).mp hf)
  obtain ⟨hp, t', ht'⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨t, rfl⟩ := A.mkQ_surjective t'
  refine ⟨P, hp, fun r h => hfP ((den _ _).mpr h), ?_⟩
  have iff_p (r : R) : r ∈ P ↔ IsInteger R (r • t) := by rw [ht', den]
  obtain ⟨u, hu⟩ := exists_integer_multiple (nonZeroDivisors R) t
  have hum := (iff_p _).mpr hu
  let M := Submodule.map (Algebra.linearMap R K) P
  -- If t·P ⊆ P, integrality would put t back in R.
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ M, t • y ∉ M := by
    by_contra! h
    have hne : M ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨j u, ⟨u, hum, rfl⟩, (map_ne_zero_iff j (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero u.2)⟩
    have hi := isIntegral_of_smul_mem_submodule M hne
      ((IsNoetherian.noetherian P).map _) t h
    apply hp.one_notMem
    rw [iff_p, one_smul]
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hi
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb : j b = _⟩ := (iff_p a).mp ha
  rw [Algebra.smul_def, mul_comm] at hb
  have hbn : b ∉ P := fun h => hy' ⟨b, h, hb⟩
  have hd (r : R) (hr : r ∈ P) : a ∣ b * r := by
    obtain ⟨z, hz : j z = _⟩ := (iff_p _).mp hr
    rw [Algebra.smul_def] at hz
    refine ⟨z, (show Function.Injective j from IsFractionRing.injective R K) ?_⟩
    rw [map_mul, map_mul, hb, hz]
    exact (mul_assoc ..).trans (mul_comm .. |>.trans (mul_assoc ..))
  intro S _ _ _ _ _
  have := isNoetherianRing P.primeCompl S inferInstance
  -- At P, the maximal ideal is principal, generated by a.
  let i := algebraMap R S
  have hc : IsUnit (i b) := map_units S (⟨b, hbn⟩ : P.primeCompl)
  have hnf : ¬IsField S := by
    rw [isField_iff_maximalIdeal_eq]
    have hm := (AtPrime.to_map_mem_maximal_iff S P u).mpr hum
    intro e
    rw [e, Ideal.mem_bot] at hm
    exact (map_ne_zero_iff i (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr
      (nonZeroDivisors.ne_zero u.2) hm
  suffices maximalIdeal S = Ideal.span {i a} from
    ((IsDiscreteValuationRing.TFAE S hnf).out 5 1).mp
      (show (maximalIdeal S).IsPrincipal from ⟨⟨_, this⟩⟩)
  rw [← AtPrime.map_eq_maximalIdeal P S]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change i r ∈ Ideal.span {i a}
    rw [← Ideal.unit_mul_mem_iff_mem _ hc, Ideal.mem_span_singleton, ← map_mul]
    exact map_dvd i (hd r hr)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha

end Normal

end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence

variable (X : Scheme) [IsIntegral X]

/-- A pole in the function field at `x` entails a pole at a DVR generizing `x`. -/
lemma generic_of_dvr (f : X.Os (genericPoint X)) (x : X)
    [IsNoetherianRing (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (hf : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.Os y) →
      f ∈ Set.range (X.generizationOs (X.genericSpecializes y))) :
    f ∈ Set.range (X.generizationOs (X.genericSpecializes x)) := by
  by_contra hm
  let := X.fieldGeneric
  let j (y) := X.generizationOs (X.genericSpecializes y)
  let := (j x).toAlgebra
  have := X.genericFraction x
  obtain ⟨P, hP, hann, hdvr⟩ := exists_dvr_pole (R := X.Os x) f hm
  obtain ⟨y, h, hg⟩ := X.exists_generizationOs_prime P
  let := (X.generizationOs h).toAlgebra
  obtain ⟨t, ht : j y t = f⟩ := hf y h (hdvr (X.Os y))
  obtain ⟨⟨a, u⟩, e : t * X.generizationOs h _ = X.generizationOs h _⟩ :=
    IsLocalization.surj P.primeCompl t
  refine u.2 (hann _ ⟨a, ?_⟩)
  rw [Algebra.smul_def, ← ht]
  change j x a = j x u * _
  have hj (b) : j x b = j y (X.generizationOs h b) := X.generizationOs_trans h _ b
  rw [hj, hj, mul_comm, ← map_mul, e]

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence

namespace Site.Gen

section Top

variable {X : Type} [TopologicalSpace X] {x y : X}
variable (g : (TopSite X).Gen x y)

lemma act_regAt {A : X → Type*} {a : TopSheets A} {s : ∀ z, A z} (h : a.RegAt x s) :
    g.act a (s x) = s y := by
  obtain ⟨U, hx, hs⟩ := h
  exact g.act_good hs ⟨hx⟩

lemma mem_of_nhds {U : Set X} (_g : (TopSite X).Gen x y) (h : U ∈ 𝓝 x) : y ∈ U :=
  mem_of_mem_nhds (_g.specializes h)

variable {R : RingSh (TopSite X)} {M N : ModSh R}

lemma actMod_regAt {s : M.Raw} (h : M.RegAt x s) :
    g.actMod M (s x) = s y := g.act_regAt h

lemma actMod_homRegOn {U : Set X} {f : ∀ z, M z →ₗ[R z] N z} (hf : M.HomRegOn N U f)
    (hx : x ∈ U) (m : M x) :
    g.actMod N (f x m) = f y (g.actMod M m) := by
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt m
  rw [g.actMod_regAt hs]
  exact g.actMod_regAt (hf hx hs)

lemma actMod_free {ι : Type*} (b : ι →₀ R x) (i : ι) :
    g.actMod (R.free ι) b i = g.actRing R (b i) := by
  obtain ⟨s, hs, rfl⟩ := (R.free ι).exists_regAt b
  rw [g.actMod_regAt hs]
  exact (g.act_regAt ((RingSh.free_regAt_iff.mp hs).1 i)).symm

lemma actMod_injective_of_freeAt {ι : Type*} (h : M.FreeAt x ι)
    (hinj : Function.Injective (g.actRing R)) :
    Function.Injective (g.actMod M) := by
  obtain ⟨U, hU, f, hf, hbij⟩ := h
  have hx := mem_of_mem_nhds hU
  have hy := g.mem_of_nhds hU
  intro m m' e
  obtain ⟨b, rfl⟩ := (hbij x hx).surjective m
  obtain ⟨b', rfl⟩ := (hbij x hx).surjective m'
  rw [g.actMod_homRegOn hf hx, g.actMod_homRegOn hf hx] at e
  refine congrArg (f x) (Finsupp.ext fun i => hinj ?_)
  rw [← g.actMod_free, ← g.actMod_free, (hbij y hy).injective e]

lemma actMod_injective_of_VBAt (h : M.VBAt x)
    (hinj : Function.Injective (g.actRing R)) :
    Function.Injective (g.actMod M) := by
  obtain ⟨ι, -, hi⟩ := h
  exact g.actMod_injective_of_freeAt hi hinj

end Top

variable {X : Scheme.{0}} {x y : X}
variable (g : (TopSite X).Gen x y)

lemma actRing_𝒪 (a : X.Os x) :
    g.actRing X.𝒪 a = X.generizationOs g.specializes a := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact (g.act_regAt hs.to𝒪).trans (hs.generizationOs g.specializes).symm

lemma actRing_𝒪_injective [IsIntegral X] :
    Function.Injective (g.actRing X.𝒪) := by
  intro a b h
  rw [g.actRing_𝒪, g.actRing_𝒪] at h
  exact X.generizationOs_injective _ h

end Site.Gen

section Generic

variable {X : Type} [TopologicalSpace X] [QuasiSober X] [IrreducibleSpace X]

/-- Generization to the generic point. -/
def genericGen (x : X) : (TopSite X).Gen x (genericPoint X) :=
  .ofSpecializes ((genericPoint_spec X).specializes trivial)

namespace Sheets

variable {A : X → Type*} {a : TopSheets A}

lemma eq_of_generic {x : X} (hinj : Function.Injective ((genericGen x).act a))
    {s t} (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s (genericPoint X) = t (genericPoint X)) :
    s x = t x := by
  rw [← (genericGen x).act_regAt hs, ← (genericGen x).act_regAt ht] at he
  exact hinj he

lemma exists_of_generic
    (hinj : ∀ x, Function.Injective ((genericGen x).act a))
    (v : A (genericPoint X)) (hv : ∀ x, v ∈ Set.range ((genericGen x).act a)) :
    ∃ s, a.RegOn Set.univ s ∧ s (genericPoint X) = v := by
  choose s hs using hv
  have : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  have hr (x) : a.RegAt x s := by
    obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
    refine ht.congr ?_
    have he := (genericGen x).act_regAt ht
    rw [e, hs] at he
    filter_upwards [ht.eventually] with y hy
    apply hinj y
    rw [hs, (genericGen y).act_regAt hy, he]
  exact ⟨s, fun x _ => hr x,
    ((genericGen _).act_regAt (hr (genericPoint X))).symm.trans (hs _)⟩

end Sheets

end Generic

namespace ModSh

variable {X : Scheme.{0}} [IsIntegral X] {M : ModSh X.𝒪}
variable {x : X}

lemma VBAt.generic_injective (hm : M.VBAt x) :
    Function.Injective ((genericGen x).actMod M) :=
  (genericGen x).actMod_injective_of_VBAt hm (genericGen x).actRing_𝒪_injective

lemma VBAt.eq_of_generic (hm : M.VBAt x)
    {s t} (hs : M.RegAt x s) (ht : M.RegAt x t)
    (he : s (genericPoint X) = t (genericPoint X)) :
    s x = t x :=
  Sheets.eq_of_generic hm.generic_injective hs ht he

lemma FreeAt.generic_of_dvr {ι : Type*} (hm : M.FreeAt x ι)
    [IsNoetherianRing (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (v : M (genericPoint X))
    (hv : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.Os y) →
      v ∈ Set.range ((genericGen y).actMod M)) :
    v ∈ Set.range ((genericGen x).actMod M) := by
  obtain ⟨U, hU, f, hf, hbij⟩ := hm
  have he := (genericGen x).mem_of_nhds hU
  obtain ⟨b, rfl⟩ := (hbij _ he).surjective v
  let j := (genericGen x).actRing X.𝒪
  suffices b ∈ Set.range (Finsupp.mapRange j (map_zero j)) by
    obtain ⟨c, rfl⟩ := this
    refine ⟨f x c, ?_⟩
    rw [(genericGen x).actMod_homRegOn hf (mem_of_mem_nhds hU)]
    exact congrArg _ (Finsupp.ext fun i => (genericGen x).actMod_free c i)
  rw [Finsupp.range_mapRange]
  intro i
  obtain ⟨r, hr⟩ := X.generic_of_dvr (b i) x (by
    intro y h hd
    have hy := mem_of_mem_nhds (h hU)
    obtain ⟨w, hw⟩ := hv y h hd
    obtain ⟨c, rfl⟩ := (hbij _ hy).surjective w
    rw [(genericGen y).actMod_homRegOn hf hy] at hw
    refine ⟨c i, ?_⟩
    rw [← (hbij _ he).injective hw, (genericGen y).actMod_free]
    exact ((genericGen y).actRing_𝒪 _).symm)
  exact ⟨r, ((genericGen x).actRing_𝒪 r).trans hr⟩

/-- Extension from the generic point. -/
lemma VB.exists_of_dvr (hm : M.VB)
    (hn : ∀ x, IsNoetherianRing (X.Os x))
    (hi : ∀ x, IsIntegrallyClosed (X.Os x))
    (v : M (genericPoint X))
    (hv : ∀ y, IsDiscreteValuationRing (X.Os y) → v ∈ Set.range ((genericGen y).actMod M)) :
    ∃ s, M.RegOn Set.univ s ∧ s (genericPoint X) = v :=
  Sheets.exists_of_generic (fun x => (hm x).generic_injective) v fun x => by
    obtain ⟨ι, -, hf⟩ := hm x
    exact hf.generic_of_dvr v fun y _ => hv y

end ModSh

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.LogFam

variable {S : LogSch} (X : LogFam S) {x y z : X.X}
variable (g : (TopSite X.X).Gen x y)

/-- Generization of differential forms. -/
def generization : (X.diff.stalk x).cdga.Hom (X.diff.stalk y).cdga :=
  g.actCDGA X.diff.cdga

lemma generization_of (a : X.X.Os x) :
    (X.generization g).f ((X.diff.stalk x).of a) =
      (X.diff.stalk y).of (X.X.generizationOs g.specializes a) :=
  (g.act_map X.diff.map_of a).trans (congrArg _ (g.actRing_𝒪 a))

lemma generization_id (a : (X.diff.stalk x).Forms) :
    (X.generization (.id x)).f a = a :=
  Site.Gen.id_act X.diff.cdga.sheets a

lemma generization_comp (k : (TopSite X.X).Gen y z)
    (a : (X.diff.stalk x).Forms) :
    (X.generization (k.comp g)).f a =
      (X.generization k).f ((X.generization g).f a) :=
  k.comp_act g X.diff.cdga.sheets a

lemma generization_raw {s : X.raw} (hs : X.RawRegAt x s) :
    (X.generization g).f (s x) = s y :=
  g.act_regAt hs

lemma generization_piece {i : ℤ} (a : (X.diff.stalk x).cdga.Piece i) :
    (X.generization g).component i a = g.actMod (X.diff.piece i) a := by
  exact GA.Piece.ext (g.act_map (X.diff.cdga.map_piece_val i) a)

private lemma graded (x : X.X) : (X.diff.stalk x).cdga.Graded :=
  GA.Exterior.isInternal

variable [IsIntegral X.X]

lemma generization_embeds (h : ∀ i, (X.diff.piece i).VBAt x) :
    (X.generization g).Embeds := by
  apply GA.Hom.embeds_of_injective _ (X.graded x) (X.graded y)
  apply (GA.Hom.injective_iff_components _ (X.graded x) (X.graded y)).mpr
  intro i a b e
  rw [X.generization_piece, X.generization_piece] at e
  exact g.actMod_injective_of_VBAt (h i) g.actRing_𝒪_injective e

lemma eq_of_generic (h : ∀ i, (X.diff.piece i).VBAt x)
    {s t : X.raw} (hs : X.RawRegAt x s) (ht : X.RawRegAt x t)
    (he : s (genericPoint X.X) = t (genericPoint X.X)) :
    s x = t x := by
  apply (X.generization_embeds (genericGen x) h).injective
  rw [X.generization_raw _ hs, X.generization_raw _ ht]
  exact he

lemma rawVal_generic_injective (h : ∀ i, (X.diff.piece i).VB) (i : ℤ) :
    Function.Injective (fun s => X.rawVal i s (genericPoint X.X)) := by
  intro s t e
  refine X.rawVal_injective i (funext fun x => ?_)
  exact X.eq_of_generic (fun j => h j x) (X.rawVal_reg s trivial) (X.rawVal_reg t trivial) e

/-- Pole test for a rational differential form to extend. -/
lemma exists_rawVal_of_dvr
    (h : ∀ i, (X.diff.piece i).VB)
    (hn : ∀ x, IsNoetherianRing (X.X.Os x))
    (hi : ∀ x, IsIntegrallyClosed (X.X.Os x))
    (v : (X.diff.stalk (genericPoint X.X)).Forms) {i : ℤ}
    (hd : v ∈ (X.diff.stalk (genericPoint X.X)).cdga.deg i)
    (hv : ∀ y, IsDiscreteValuationRing (X.X.Os y) →
      v ∈ Set.range (X.generization (genericGen y)).f) :
    ∃ s, X.rawVal i s (genericPoint X.X) = v := by
  let p : (X.diff.stalk (genericPoint X.X)).cdga.Piece i := ⟨v, hd⟩
  obtain ⟨t, ht, e⟩ := (h i).exists_of_dvr hn hi p (by
    intro y hy
    obtain ⟨r, er⟩ := hv y hy
    have rd := (X.generization_embeds (genericGen y) (fun j => h j y)).mem (er.symm ▸ hd)
    let a : (X.diff.stalk y).cdga.Piece i := ⟨r, rd⟩
    refine ⟨a, (X.generization_piece (genericGen y) a).symm.trans ?_⟩
    exact GA.Piece.ext er)
  let r : ∀ x, (X.diff.stalk x).cdga.Piece i := t
  let u : X.raw := fun x => (r x).val
  obtain ⟨s, hs⟩ := X.exists_rawVal u (i := i) (fun x => (r x).property)
    (fun _ hx => (X.diff.cdga.map_piece_val i).regAt (ht hx))
  refine ⟨s, ?_⟩
  rw [hs]
  exact congrArg GA.Piece.val e

end OAI.NumberTheory.Transcendence.LogFam

/-! ## Simple poles of logarithmic forms

At a DVR, regular forms give a sign-stable subring `S` of rational
forms containing functions and their differentials on the valuation
ring. It suffices to know these inclusions. We construct a larger
subring containing all dlogs, multiplying which by any small function
lands in `S`.
-/

namespace OAI.NumberTheory.Transcendence.Diff

variable {K : Type*} [Field K] {P : Prelog K} (D : Diff P)

/-- dlog in a field, set to 0 on 0. -/
def logDx (a : K) : D.Forms := a⁻¹ • D.Dx a

lemma smul_logDx (a : K) : a • D.logDx a = D.Dx a := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · rw [logDx, smul_smul, mul_inv_cancel₀ h, one_smul]

lemma logDx_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    D.logDx (a * b) = D.logDx a + D.logDx b := by
  apply smul_right_injective _ (mul_ne_zero ha hb)
  dsimp only
  rw [smul_logDx, Dx_mul, ← smul_def, ← smul_def, smul_add, mul_smul,
    mul_smul, smul_logDx, smul_comm a b, smul_logDx, add_comm]

lemma logDx_mem (a : K) : D.logDx a ∈ D.cdga.deg 1 := by
  rw [logDx, smul_def]
  exact D.cdga.mul_mem (D.of_mem _) (D.Dx_mem _)

lemma logDx_zpow {a : K} (ha : a ≠ 0) (n : ℤ) :
    D.logDx (a ^ n) = n • D.logDx a := by
  let f : Kˣ →* Multiplicative D.Forms := MonoidHom.mk'
    (fun u => .ofAdd (D.logDx u)) (fun u v => congrArg _ (D.logDx_mul u.ne_zero v.ne_zero))
  let u := Units.mk0 a ha
  change D.logDx ((u : K) ^ n) = _
  rw [← Units.val_zpow_eq_zpow_val]
  exact congrArg Multiplicative.toAdd (map_zpow f u n)

open WithZero

lemma exists_log_subring (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
    (S : Subring D.Forms)
    (hsign : ∀ a ∈ S, D.cdga.sign a ∈ S)
    (h : ∀ a, v a ≤ 1 → D.of a ∈ S ∧ D.Dx a ∈ S) :
    ∃ L : Subring D.Forms, S ≤ L ∧ (∀ a, D.logDx a ∈ L) ∧
      (∀ a, v a < 1 → ∀ b ∈ L, a • b ∈ S) := by
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  let δ := D.logDx π
  have hδ : δ ∈ D.cdga.deg 1 := D.logDx_mem π
  have hp : π ≠ 0 := by simp [← map_ne_zero v, hπ]
  let L : Subring D.Forms := {
    carrier := {z | ∃ x ∈ S, ∃ y ∈ S, x + y * δ = z}
    zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
    one_mem' := ⟨1, S.one_mem, 0, S.zero_mem, by simp⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨z, hz, w, hw, rfl⟩
      exact ⟨_, S.add_mem hx hz, _, S.add_mem hy hw, by rw [add_mul, add_add_add_comm]⟩
    neg_mem' := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨_, S.neg_mem hx, _, S.neg_mem hy, by rw [neg_mul, neg_add]⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨z, hz, w, hw, rfl⟩
      refine ⟨_, S.mul_mem hx hz, _,
        S.add_mem (S.mul_mem hx hw) (S.mul_mem hy (hsign z hz)), ?_⟩
      have h0 : y * δ * (w * δ) = 0 := by
        rw [mul_assoc, ← mul_assoc δ, D.cdga.comm_deg_one hδ, mul_assoc _ δ δ,
          D.cdga.mul_self_odd odd_one hδ, mul_zero, mul_zero]
      rw [add_mul, add_mul, mul_add, mul_add, h0, add_zero, mul_assoc y δ,
        D.cdga.comm_deg_one hδ, ← mul_assoc, ← mul_assoc, add_assoc] }
  have hL : S ≤ L := fun x hx => ⟨x, hx, 0, S.zero_mem, by simp⟩
  refine ⟨L, hL, ?_, ?_⟩
  · intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp [logDx]
    have hd : D.logDx π ∈ L := ⟨0, S.zero_mem, 1, S.one_mem, by simp [δ]⟩
    let n := log (v a)
    have hva := (map_ne_zero v).mpr ha
    have e : v (a * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, hπ, ← exp_zsmul, smul_neg, smul_eq_mul, mul_one]
      change v a * exp (-(log (v a))) = 1
      rw [exp_neg, exp_log hva, mul_inv_cancel₀ hva]
    have hom : D.logDx (a * π ^ n) ∈ L := hL (by
      rw [logDx, smul_def]
      exact S.mul_mem (h _ (by rw [map_inv₀, e, inv_one])).1 (h _ e.le).2)
    rw [D.logDx_mul ha (zpow_ne_zero _ hp), D.logDx_zpow hp] at hom
    simpa using L.sub_mem hom (L.zsmul_mem hd n)
  · rintro a ha _ ⟨x, hx, y, hy, rfl⟩
    rw [smul_add, D.smul_def, ← mul_smul_comm]
    refine S.add_mem (S.mul_mem (h _ ha.le).1 hx) (S.mul_mem hy ?_)
    rw [← div_mul_cancel₀ a hp, mul_smul, D.smul_logDx, smul_def]
    refine S.mul_mem (h _ ?_).1 (h _ ?_).2
    · rw [map_div₀, hπ, div_le_iff₀ (by simp), one_mul]
      rcases eq_or_ne (v a) 0 with h' | h'
      · rw [h']; simp
      rw [← exp_log h', exp_le_exp]
      rw [← exp_log h', ← exp_zero, exp_lt_exp] at ha
      omega
    · rw [hπ, ← exp_zero, exp_le_exp]
      decide

end OAI.NumberTheory.Transcendence.Diff
