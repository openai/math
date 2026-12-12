module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.ChowModel
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Family generators and face geometry
-/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme

universe u
variable {X Y : Scheme.{u}}

lemma Hom.injective_mapOs_of_dominant (f : X ⟶ Y) [IsIntegral X] [IsReduced Y]
    [IsDominant f] [QuasiCompact f] (x : X) :
    Function.Injective (f.mapOs x) := by
  obtain ⟨U,hx⟩ := IdealSheafData.exists_mem_affine (f x)
  apply U.2.stalkMap_injective f x hx
  intro s hs
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  rw [← (Y.presheaf.germ _ _ hx).hom.map_zero]
  congr 1
  apply f.app_injective
  apply germ_injective_of_isIntegral X x hx
  rw [f.germ_stalkMap_apply] at hs
  simpa using hs

lemma isPrincipalIdealRing_os_of_regular {x : X} [IsRegularLocalRing (X.Os x)]
    (hx : Order.coheight x ≤ 1) : IsPrincipalIdealRing (X.Os x) := by
  have : IsDomain (X.Os x) := IsRegularLocalRing.isDomain _
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 6 1).mp
  rw [coheight_of_regular] at hx
  have h : IsLocalRing.embeddingDim (X.Os x) ≤ 1 := by exact_mod_cast hx
  exact h

lemma Hom.flat_of_pid (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [QuasiCompact f] (h : ∀ y, IsPrincipalIdealRing (Y.Os y)) :
    Flat f := by
  apply Flat.of_stalkMap
  intro x
  let := (f.mapOs x).toAlgebra
  have : Module.IsTorsionFree (Y.Os (f x)) (X.Os x) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (f.injective_mapOs_of_dominant x)
  exact inferInstanceAs (Module.Flat (Y.Os (f x)) (X.Os x))

end Scheme

namespace SFT

variable (k : Type) [Field k]

namespace Family

abbrev line := affSpace Unit (Sp k)

lemma line_integral : IsIntegral (line k).X := by
  change IsIntegral 𝔸(Unit; Sp k)
  infer_instance

lemma line_smooth : Smooth (line k).π := by
  change Smooth (𝔸(Unit; Sp k) ↘ Sp k)
  infer_instance

lemma line_rdim (x : (line k).X) : (line k).π.rdim x = 1 :=
  (AffineSpace.rdim x).trans (by simp)

attribute [local instance] line_integral line_smooth

lemma line_pid (x : (line k).X) : IsPrincipalIdealRing ((line k).X.Os x) := by
  have := (line k).π.isRegularLocalRing x
  apply Scheme.isPrincipalIdealRing_os_of_regular
  rw [← Nat.cast_one, ← line_rdim k x, (line k).π.rdim_eq]
  exact le_add_self

def endpoint (n : ℕ) : base (Sp k) ⟶ line k :=
  toAffSpace _ (fun _ => n)

instance (n : ℕ) : IsClosedImmersion (endpoint k n).hom := by
  have : IsClosedImmersion ((endpoint k n).hom ≫ (line k).π) := by
    rw [(endpoint k n).over]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact .of_comp _ (line k).π

lemma endpoint_cartier (n : ℕ) : (endpoint k n).hom.ker.IsCartier := by
  have := instLocallyNoetherian (line k)
  refine ⟨Scheme.IdealSheafData.fg _, fun x => ?_⟩
  let i := (endpoint k n).hom
  have : Subsingleton (base (Sp k)).X :=
    inferInstanceAs (Subsingleton (Sp k))
  have := line_pid k x
  obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal (i.ker.stalk x)).principal
  refine ⟨a, mem_nonZeroDivisors_of_ne_zero ?_, ha⟩
  rintro rfl
  have hx : i.ker.stalk x = ⊥ := ha.trans (by simp)
  have hm : x ∈ i.ker.support := by
    rw [i.ker.mem_support_iff_stalk_ne_top, hx]
    exact bot_ne_top
  obtain ⟨y,rfl⟩ := (i.mem_support_ker _).mp hm
  have hh : Order.height (i y) = 0 := by
    rw [i.height_of_isClosedImmersion, Order.height_eq_zero]
    exact fun _ _ => (Subsingleton.elim ..).le
  have hf := i.colength_ker y
  rw [Scheme.IdealSheafData.colength, hx, Module.length_quotient,
    ← Module.length_eq_coheight] at hf
  have hy : IsMax (i y) := by
    rw [← Scheme.length_os_lt_top, hf, Scheme.length_os_lt_top]
    exact fun _ _ => (Subsingleton.elim ..).le
  have h := (line k).π.rdim_eq (i y)
  rw [line_rdim, hh, Order.coheight_eq_zero.mpr hy] at h
  simp at h

variable {k} (X : SchFT k)

lemma face_sq (n : ℕ) :
    IsPullback (X.face n) (toBase X) (snd X _) (endpoint k n) := by
  have w : X.face n ≫ snd X _ = toBase X ≫ endpoint k n := by
    rw [face_snd]
    apply affSpace_ext
    simp [endpoint]
  refine IsPullback.mk' w ?_ ?_
  · intro T f g h _
    simpa using h =≫ fst _ _
  · intro T a b h
    refine ⟨a ≫ fst _ _, prod_ext ?_ ?_, Subsingleton.elim ..⟩
    · simp
    · rw [h, Category.assoc, Category.assoc, w, ← Category.assoc (fst _ _),
          ← Category.assoc]
      congr 1
      exact Subsingleton.elim ..

instance (n : ℕ) : IsClosedImmersion (X.face n).hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_hom (face_sq X n)).flip inferInstance

lemma smooth_cylinder [Smooth X.π] : Smooth X.cylinder.π := by
  rw [← (fst X (line k)).over]
  have : Smooth (fst X (line k)).hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X (line k)).flip inferInstance
  infer_instance

lemma face_cartier [Smooth X.π] (n : ℕ) : (X.face n).hom.ker.IsCartier := by
  have : Smooth (snd X (line k)).hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X (line k)) inferInstance
  rw [Scheme.IdealSheafData.ker_of_closed_pullback (isPullback_hom (face_sq X n))]
  exact (endpoint_cartier k n).comap (snd X (line k)).hom

variable {X} {a : ℕ} (p : X.Family a)

lemma generic_spec : IsGenericPoint p.generic p.ideal.support := by
  rw [p.support_ideal, cycle, Cycles.support_prime]
  rfl

lemma isFamily : IsFamily a p.ideal where
  integral := by
    rw [ideal, cycle, Cycles.support_prime]
    infer_instance
  codim x hx := by
    have h := p.generic_spec
    have e : x = p.generic :=
      ((h.specializes hx.1).antisymm (hx.2 h.mem (h.specializes hx.1))).eq.symm
    rw [e,p.codim]
  dominant := by
    constructor
    apply p.horizontal.mono
    rintro _ rfl
    obtain ⟨x,hx⟩ := show p.generic ∈ Set.range p.ideal.subschemeι by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact p.generic_spec.mem
    exact ⟨x, by simp [hx]⟩

lemma family_iff (I : X.cylinder.X.IdealSheafData) :
    IsFamily a I ↔ ∃ p : X.Family a, p.ideal = I := by
  refine ⟨fun h => ?_, by rintro ⟨p,rfl⟩; exact p.isFamily⟩
  have := h.integral
  have := h.dominant
  have g := genericPoint_spec I.subscheme
  have g' := g.image I.subschemeι.continuous
  rw [Set.image_univ, I.range_subschemeι, I.support.isClosed.closure_eq] at g'
  have m : Maximal (· ∈ I.support) _ := ⟨g'.mem, fun _ hy _ => g'.specializes hy⟩
  have g'' := g.image (I.subschemeι ≫ (snd X _).hom).continuous
  rw [Set.image_univ, Scheme.Hom.denseRange _ |>.closure_eq] at g''
  refine ⟨⟨_, h.codim _ m, dense_iff_closure_eq.mpr g''⟩, ?_⟩
  rw [ideal, cycle, Cycles.support_prime,
    show Closeds.closure _ = I.support from SetLike.coe_injective g']
  refine le_antisymm ?_ ?_
  · nth_rw 2 [← I.ker_subschemeι]
    rw [← Scheme.IdealSheafData.comap_eq_bot_iff,
      ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
    apply top_unique
    intro x _
    change I.subschemeι x ∈ (I.support : Set X.cylinder.X)
    rw [← I.range_subschemeι]
    exact ⟨x,rfl⟩
  · rw [Scheme.IdealSheafData.vanishingIdeal_support]
    exact I.le_radical

def total := X.cylinder.closedSub p.ideal

def incl : p.total ⟶ X.cylinder := X.cylinder.closedImm p.ideal

def proj : p.total ⟶ line k := p.incl ≫ snd _ _

instance : IsIntegral p.total.X := p.isFamily.integral

instance : IsClosedImmersion p.incl.hom :=
  inferInstanceAs (IsClosedImmersion (X.cylinder.closedImm p.ideal).hom)

instance : IsDominant p.proj.hom := p.isFamily.dominant

instance : Flat p.proj.hom := p.proj.hom.flat_of_pid (line_pid k)

lemma ker_incl : p.incl.hom.ker = p.ideal := p.ideal.ker_subschemeι

lemma range_incl : Set.range p.incl.hom = p.cycle.support := by
  rw [← p.support_ideal]
  exact p.ideal.range_subschemeι

variable (n : ℕ)

def fiber : SchFT k := X.closedSub (p.faceIdeal n)

def fiberIncl : p.fiber n ⟶ X := X.closedImm _

def fiberFace : p.fiber n ⟶ p.total :=
  (X.face n).closedSub _ _ le_rfl

instance : IsClosedImmersion (p.fiberIncl n).hom :=
  inferInstanceAs (IsClosedImmersion (X.closedImm (p.faceIdeal n)).hom)

lemma fiber_sq :
    IsPullback (p.fiberIncl n) (p.fiberFace n) (X.face n) p.incl :=
  isPullback_of_hom ((X.face n).isPullback_closedSub p.ideal).flip

lemma fiberFace_sq :
    IsPullback (p.fiberFace n) (toBase _) p.proj (endpoint k n) := by
  rw [show toBase (p.fiber n) = p.fiberIncl n ≫ toBase _ from Subsingleton.elim ..]
  exact (p.fiber_sq n).flip.paste_vert (face_sq X n)

instance : IsClosedImmersion (p.fiberFace n).hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_hom (p.fiber_sq n)) inferInstance

lemma fiberFace_cartier : (p.fiberFace n).hom.ker.IsCartier := by
  rw [Scheme.IdealSheafData.ker_of_closed_pullback
    (isPullback_hom (p.fiberFace_sq n))]
  exact (endpoint_cartier k n).comap _

lemma ker_fiberIncl : (p.fiberIncl n).hom.ker = p.faceIdeal n :=
  (p.faceIdeal n).ker_subschemeι

lemma support_faceIdeal :
    (p.faceIdeal n).support = p.cycle.support.preimage (X.face n).hom.continuous := by
  rw [faceIdeal, Scheme.IdealSheafData.support_comap, support_ideal]

lemma range_fiberIncl : Set.range (p.fiberIncl n).hom = (p.faceIdeal n).support :=
  (p.faceIdeal n).range_subschemeι

variable [Smooth X.π]

attribute [local instance] smooth_cylinder

lemma coheight_incl (y : p.total.X) :
    Order.coheight (p.incl.hom y) = Order.coheight y + a := by
  have hle (z : p.total.X) : p.incl.hom z ≤ p.generic := by
    apply p.generic_spec.specializes
    rw [support_ideal, ← p.range_incl]
    exact ⟨z,rfl⟩
  have dim : topologicalKrullDim p.total.X = Order.height p.generic := by
    obtain ⟨z,hz⟩ := show p.generic ∈ Set.range p.incl.hom by
      rw [p.range_incl, ← support_ideal]
      exact p.generic_spec.mem
    rw [← hz, p.incl.hom.height_of_isClosedImmersion]
    apply Scheme.dim_eq_height
    intro x
    rw [← p.incl.hom.le_iff_of_isPreimmersion, hz]
    exact hle _
  have h := p.total.π.height_add_coheight y
  rw [dim, WithBot.coe_eq_coe] at h
  have e := X.cylinder.π.rdim_eq p.generic
  rw [(X.cylinder.π.smoothAt _).rdim_of_le (hle y),
    X.cylinder.π.rdim_eq, p.incl.hom.height_of_isClosedImmersion, p.codim, ← h, add_assoc] at e
  exact (WithTop.add_left_inj (p.total.π.height_lt_top y).ne).mp e

lemma coheight_fiberIncl (y : (p.fiber n).X) :
    Order.coheight ((p.fiberIncl n).hom y) = Order.coheight y + a := by
  suffices Order.coheight ((p.fiberIncl n).hom y) + 1 = Order.coheight y + a + 1 from
    (WithTop.add_right_inj ENat.one_ne_top).mp this
  rw [← (X.face n).hom.coheight_of_cartier (face_cartier X n),
      ← Scheme.Hom.comp_apply, (isPullback_hom (p.fiber_sq n)).w, Scheme.Hom.comp_apply,
      p.coheight_incl, (p.fiberFace n).hom.coheight_of_cartier (p.fiberFace_cartier n),
      add_right_comm]

lemma codim_face : X.CodimGE a (p.faceIdeal n).support := by
  intro x hx
  obtain ⟨y,rfl⟩ := show x ∈ Set.range (p.fiberIncl n).hom by
    rwa [p.range_fiberIncl]
  rw [p.coheight_fiberIncl]
  exact le_add_self

lemma coeff_eval (y : (p.fiber n).X) (hy : IsMax y) :
    Order.coheight ((p.fiberIncl n).hom y) = a ∧
      ∃ m : ℕ, 0 < m ∧ Module.length ((p.fiber n).X.Os y) ((p.fiber n).X.Os y) = m ∧
      (p.eval n).coeff ((p.fiberIncl n).hom y) = m := by
  have h : Order.coheight ((p.fiberIncl n).hom y) = a := by
    rw [p.coheight_fiberIncl, Order.coheight_eq_zero.mpr hy, zero_add]
  let i := (p.fiberIncl n).hom
  have hm := (i.maximal_support_ker y).mpr hy
  have hpos := Scheme.IdealSheafData.colength_pos.mpr hm.1
  have hf := (Scheme.IdealSheafData.colength_lt_top hm).ne
  refine ⟨h, _, ENat.toNat_pos hpos.ne' hf, ?_, ?_⟩
  · rw [ENat.natCast_toNat hf, i.colength_ker]
  · have e : p.eval n = X.fundamental a i.ker := by rw [p.ker_fiberIncl]; rfl
    rw [e, fundamental_coeff, ite_eq_left ⟨h, hm⟩]
    rfl

end Family

end SFT

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AlgebraicGeometry.SFT

theorem ChowModel.assemblyStep : ChowModel where
  family := Family.family_iff
  flat p := inferInstanceAs (Flat p.proj.hom)
  coeff p n := p.coeff_eval n
  pullback p n := ⟨_, isPullback_hom (p.fiber_sq n)⟩

end OAI.NumberTheory.Transcendence
