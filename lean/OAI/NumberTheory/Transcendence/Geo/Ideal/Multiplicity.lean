module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
public import Mathlib.RingTheory.Length
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.LocalRing.Length

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

lemma length_os_lt_top [IsLocallyNoetherian X] :
    Module.length (X.Os x) (X.Os x) < ⊤ ↔ IsMax x := by
  rw [lt_top_iff_ne_top, Module.length_ne_top_iff, ← isArtinianRing_iff_isFiniteLength]
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero, and_iff_right (inferInstanceAs (IsNoetherianRing (X.Os x))),
    Ring.krullDimLE_iff,
    show ringKrullDim (X.Os x) = Order.coheight x from ringKrullDim_stalk_eq_coheight x,
    ← WithBot.coe_natCast, WithBot.coe_le_coe, Nat.cast_zero,
    nonpos_iff_eq_zero, Order.coheight_eq_zero]

namespace IdealSheafData

def colength (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  Module.length (X.Os x) (X.Os x ⧸ I.stalk x)

variable {I J : X.IdealSheafData}

lemma colength_pos : 0 < I.colength x ↔ x ∈ I.support := by
  rw [colength, Module.length_pos_iff, Ideal.Quotient.nontrivial_iff, mem_support_iff_stalk_ne_top]

lemma colength_eq_zero : I.colength x = 0 ↔ x ∉ I.support := by
  rw [← colength_pos, not_lt, nonpos_iff_eq_zero]

@[simp] lemma colength_top (x : X) : (⊤ : X.IdealSheafData).colength x = 0 :=
  colength_eq_zero.mpr (by rw [mem_support_iff_stalk_ne_top, stalk_top]; exact not_not_intro rfl)

lemma colength_anti (h : I ≤ J) (x : X) : J.colength x ≤ I.colength x := by
  rw [colength, colength, Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti (stalk_mono h x)

end IdealSheafData

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma mem_support_ker (x : X) : x ∈ i.ker.support ↔ x ∈ Set.range i := by
  change x ∈ (i.ker.support : Set X) ↔ _
  rw [support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]

lemma maximal_support_ker (y : Y) :
    Maximal (· ∈ i.ker.support) (i y) ↔ IsMax y := by
  constructor
  · intro h z hz
    exact i.le_iff_of_isPreimmersion.mp (h.2 ((i.mem_support_ker _).mpr (Set.mem_range_self z))
      (i.le_iff_of_isPreimmersion.mpr hz))
  · intro h
    refine ⟨(i.mem_support_ker _).mpr (Set.mem_range_self y), fun x hx hle => ?_⟩
    obtain ⟨z,rfl⟩ := (i.mem_support_ker _).mp hx
    exact i.le_iff_of_isPreimmersion.mpr (h (i.le_iff_of_isPreimmersion.mp hle))

lemma _root_.RingHom.length_quotient_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Module.length R (R ⧸ RingHom.ker f) = Module.length S S := by
  let := f.toAlgebra
  have hs : Function.Surjective (algebraMap R S) := hf
  exact (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs).toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective hs)
lemma colength_ker (y : Y) :
    i.ker.colength (i y) = Module.length (Y.Os y) (Y.Os y) := by
  rw [colength,stalk_ker]
  exact RingHom.length_quotient_ker _ (SurjectiveOnStalks.stalkMap_surjective i y)

lemma coheight_of_cartier [IsLocallyNoetherian X] (h : i.ker.IsCartier) (y : Y) :
    Order.coheight (i y) = Order.coheight y + 1 := by
  have hs : Function.Surjective (i.mapOs y) := SurjectiveOnStalks.stalkMap_surjective i y
  obtain ⟨a,ha,he⟩ := h.exists_stalk (i y)
  rw [stalk_ker] at he
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, WithBot.coe_one]
  simp only [← ringKrullDim_stalk_eq_coheight]
  change ringKrullDim (X.Os (i y)) = ringKrullDim (Y.Os y) + 1
  rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs), he]
  exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors ha
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (i.mapOs y))
      (he.ge (Ideal.subset_span rfl)))).symm

end Hom

namespace IdealSheafData

variable {I J : X.IdealSheafData}

lemma colength_subscheme (I : X.IdealSheafData) (z : I.subscheme) :
    I.colength (I.subschemeι z) = Module.length (I.subscheme.Os z) (I.subscheme.Os z) := by
  simpa using I.subschemeι.colength_ker z

lemma maximal_support (I : X.IdealSheafData) (z : I.subscheme) :
    Maximal (· ∈ I.support) (I.subschemeι z) ↔ IsMax z := by
  simpa using I.subschemeι.maximal_support_ker z

lemma colength_lt_top_iff [IsLocallyNoetherian X] (hx : x ∈ I.support) :
    I.colength x < ⊤ ↔ Maximal (· ∈ I.support) x := by
  have := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  obtain ⟨z,rfl⟩ := I.range_subschemeι.ge hx
  rw [colength_subscheme, maximal_support, length_os_lt_top]

lemma colength_lt_top [IsLocallyNoetherian X] (hx : Maximal (· ∈ I.support) x) :
    I.colength x < ⊤ :=
  (colength_lt_top_iff hx.1).mpr hx

lemma colength_lt_top_of_forall (h : x ∈ I.support → I.colength x < ⊤) :
    I.colength x < ⊤ := by
  by_cases hx : x ∈ I.support
  · exact h hx
  · rw [colength_eq_zero.mpr hx]; exact bot_lt_top

lemma IsCartier.coheight_subscheme [IsLocallyNoetherian X] (h : I.IsCartier)
    (z : I.subscheme) :
    Order.coheight (I.subschemeι z) = Order.coheight z + 1 :=
  I.subschemeι.coheight_of_cartier (by simpa) z

lemma IsCartier.maximal_iff [IsLocallyNoetherian X] (h : I.IsCartier)
    (hx : x ∈ I.support) :
    Maximal (· ∈ I.support) x ↔ Order.coheight x = 1 := by
  obtain ⟨z,rfl⟩ := I.range_subschemeι.ge hx
  rw [maximal_support,h.coheight_subscheme,← Order.coheight_eq_zero]
  simp

lemma IsCartier.coheight [IsLocallyNoetherian X] (h : I.IsCartier)
    (hx : Maximal (· ∈ I.support) x) :
    Order.coheight x = 1 :=
  (h.maximal_iff hx.1).mp hx

lemma IsCartier.colength_lt_top [IsLocallyNoetherian X] (h : I.IsCartier)
    (hx : Order.coheight x = 1) : I.colength x < ⊤ :=
  colength_lt_top_of_forall fun g => (colength_lt_top_iff g).mpr ((h.maximal_iff g).mpr hx)

private lemma length_one [IsReduced Y] {y : Y} (hy : IsMax y) :
    Module.length (Y.Os y) (Y.Os y) = 1 := by
  have : Ring.KrullDimLE 0 (Y.Os y) :=
    krullDimLE_of_coheight_le (by rw [Order.coheight_eq_zero.mpr hy]; exact bot_le)
  let : Field (Y.Os y) := Ring.KrullDimLE.isField_of_isReduced.toField
  exact Module.length_eq_one ..

lemma colength_eq_one [IsReduced I.subscheme] (hx : Maximal (· ∈ I.support) x) :
    I.colength x = 1 := by
  obtain ⟨z,rfl⟩ := I.range_subschemeι.ge hx.1
  rw [colength_subscheme]
  exact length_one ((I.maximal_support z).mp hx)

lemma colength_vanishingIdeal {s : Closeds X} (hx : Maximal (· ∈ s) x) :
    (vanishingIdeal s).colength x = 1 :=
  colength_eq_one (by
    rw [SetLike.coe_injective (coe_support_vanishingIdeal _)]
    exact hx)

open scoped Pointwise in
lemma IsCartier.colength_mul (h : I.IsCartier) (J : X.IdealSheafData) (x : X) :
    (I * J).colength x = I.colength x + J.colength x := by
  obtain ⟨a,ha,he⟩ := h.exists_stalk x
  rw [colength,stalk_mul,colength,colength,he,
    show Ideal.span {a} * J.stalk x = a • J.stalk x from Submodule.ideal_span_singleton_smul ..,
    add_comm]
  exact Module.length_eq_add_of_exact _ _ (Ideal.mulQuot_injective _ ha)
    (Ideal.quotOfMul_surjective _) (Ideal.exact_mulQuot_quotOfMul _)

lemma IsCartier.colength_pow (h : I.IsCartier) (x : X) (n : ℕ) :
    (I ^ n).colength x = n * I.colength x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',h.colength_mul,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

variable {ι : Type*} {D : ι → X.IdealSheafData}

lemma colength_prod (h : ∀ i, (D i).IsCartier) (x : X) (s : Finset ι) :
    (∏ i ∈ s, D i).colength x = ∑ i ∈ s, (D i).colength x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,(h i).colength_mul,ih,Finset.sum_insert hi]

lemma _root_.RingHom.Flat.length_map {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] {f : R →+* S} [IsLocalHom f]
    (h : f.Flat) (I : Ideal R) :
    Module.length S (S ⧸ I.map f) =
      Module.length R (R ⧸ I) *
      Module.length S (S ⧸ (IsLocalRing.maximalIdeal R).map f) := by
  let := f.toAlgebra
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have : Module.Flat R S := h
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv.length_eq.trans
    (IsLocalRing.length_baseChange ..)

lemma colength_vanishingIdeal_closure (x : X) :
    (vanishingIdeal (Closeds.closure {x})).colength x = 1 :=
  colength_vanishingIdeal ⟨subset_closure rfl,
    fun _ hy _ => specializes_iff_mem_closure.mpr hy⟩

lemma colength_comap (I : X.IdealSheafData) (f : Y ⟶ X) [Flat f] (y : Y) :
    (I.comap f).colength y = I.colength (f y) *
      ((vanishingIdeal (Closeds.closure {f y})).comap f).colength y := by
  have h : (f.mapOs y).Flat := Flat.stalkMap f y
  unfold colength
  rw [stalk_comap,stalk_comap,h.length_map,h.length_map ((vanishingIdeal _).stalk _)]
  rw [show Module.length _ (_ ⧸ (vanishingIdeal _).stalk (f y)) = _ from
    colength_vanishingIdeal_closure _, one_mul]

end IdealSheafData

end AlgebraicGeometry.Scheme
