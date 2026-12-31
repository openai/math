module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.AllValid.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.NumberTheory.Langlands.Witt.FrobFixed
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The rational frame group has invariant volume

Its coefficient algebra (Frobenius fixed points) is a product of fields,
finite dimensional by independence descent. Thus the modular character
is trivial. We don't need to explicitly identify any of the fields.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.J

open AG _root_.OAI.NumberTheory.Langlands.Witt Set Matrix
open scoped Laurent.PAdic

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) {E : Type} (σ : Equiv.Perm E)

local notation "L" => Laurent p k

def coeff : Subalgebra ℚ_[p] (E → L) where
  carrier := {x | ∀ e, Laurent.frob (x e) = x (σ e)}
  algebraMap_mem' := fun x _ => Laurent.frob_algebraMap x
  add_mem' h h' e := (map_add _ _ _).trans (congrArg₂ _ (h e) (h' e))
  mul_mem' h h' e := (map_mul _ _ _).trans (congrArg₂ _ (h e) (h' e))

local notation "R" => (coeff p k σ)

private instance [Finite E] : Module.Finite ℚ_[p] R := by
  classical
  obtain ⟨s,hs,h,li⟩ := exists_linearIndependent L (R : Set (E → L))
  have := li.finite
  let := Fintype.ofFinite s
  have span : Submodule.span ℚ_[p] s = (R).toSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr hs) ?_
    intro x hx
    have xx : x ∈ Submodule.span L s := by rw [h]; exact Submodule.subset_span hx
    rw [← Subtype.range_val (s := s),Submodule.mem_span_range_iff_exists_fun] at xx ⊢
    obtain ⟨c,hc⟩ := xx
    have h' : ∑ i : s, Laurent.frob (c i) • i.val = x := by
      funext e
      obtain ⟨e,rfl⟩ := σ.surjective e
      have t := congrArg Laurent.frob (congrFun hc e)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,map_sum,map_mul,
          show ∀ i : s, Laurent.frob (i.val e) = i.val (σ e) from fun i => hs i.prop e,
          hx e] using t
    have hz := Fintype.linearIndependent_iff.mp li (fun i => Laurent.frob (c i) - c i)
      (by simp only [sub_smul, Finset.sum_sub_distrib,hc,h',sub_self])
    choose y hy using fun i => (Laurent.frob_fixed_iff _).mp (sub_eq_zero.mp (hz i))
    exact ⟨y,by simpa only [← hy,algebraMap_smul] using hc⟩
  change Module.Finite ℚ_[p] (R).toSubmodule
  exact Module.Finite.iff_fg.mpr (Submodule.fg_def.mpr ⟨s,finite_coe_iff.mp inferInstance,span⟩)

section

variable {n} {A : Type} [CommRing A]
local notation "mat" => Matrix (Fin n) (Fin n)

-- Lift GL if lift matrix entries and inverse.
lemma liftGL {I : Type} {D : I → Type} [∀ i, CommRing (D i)] (f : ∀ i, A →+* D i)
    (inj : ∀ a b, (∀ i, f i a = f i b) → a = b) (g : ∀ i, MGL n (D i))
    (h : ∀ t s, ∃ a, ∀ i, f i a = (g i).val t s)
    (h' : ∀ t s, ∃ a, ∀ i, f i a = ((g i)⁻¹).val t s) :
    ∃ x : MGL n A, ∀ i, GeneralLinearGroup.map (f i) x = g i := by
  choose x hx using h
  choose y hy using h'
  have ext (z : mat A) (hz : ∀ i, (f i).mapMatrix z = 1) : z = 1 := by
    ext t s; apply inj; intro i
    exact congrArg (· t s) ((hz i).trans (map_one (f i).mapMatrix).symm)
  have a i : (f i).mapMatrix (of x) = (g i).val := Matrix.ext fun t s => hx t s i
  have b i : (f i).mapMatrix (of y) = ((g i)⁻¹).val := Matrix.ext fun t s => hy t s i
  exact ⟨⟨of x,of y, ext _ (by simp only [map_mul,a,b]; simp),
    ext _ (by simp only [map_mul,a,b]; simp)⟩,fun i => Units.ext (a i)⟩

end

local notation "G" => J p k n σ
local notation "mg" => GeneralLinearGroup.map

variable {p k n σ}

def ev (e : E) : R →+* L :=
  (Pi.evalRingHom _ e).comp (R).val.toRingHom

def proj : MGL n R →* G where
  toFun x := mk (fun e => mg (ev e) x) (by
    ext e i j
    obtain ⟨e,rfl⟩ := σ.surjective e
    rw [Gauge.shiftMap_apply,Equiv.symm_apply_apply]
    exact (x.val i j).property e)
  map_one' := J.ext (funext fun e => map_one (mg (ev e) : MGL n R →* _))
  map_mul' a b := J.ext (funext fun e => map_mul (mg (ev e)) a b)

lemma bij_proj : Function.Bijective (proj : MGL n R →* G) := by
  constructor
  · intro x y h
    ext i j e
    exact congrArg (fun x : G => (gauge x e).val i j) h
  intro x
  have lifts (y : G) i j : ∃ a : R, ∀ e, ev e a = (gauge y e).val i j :=
    ⟨⟨_,fun e => fixed_entry y e i j⟩,fun _ => rfl⟩
  obtain ⟨g,hg⟩ := liftGL ev (fun _ _ h => Subtype.ext (funext h))
    (gauge x) (lifts x) (by simpa using lifts x⁻¹)
  exact ⟨g,J.ext (funext hg)⟩

lemma cont_mg (e : E) :
    Continuous (mg (ev e) : MGL n R →* MGL n L) := by
  have c : Continuous (ev e : R →+* L) :=
    (continuous_apply e).comp continuous_subtype_val
  have t : Continuous (fun x : MGL n R => (mg (ev e) x).val) :=
    continuous_matrix fun i j => c.comp (Units.continuous_val.matrix_elem i j)
  refine Units.continuous_iff.mpr ⟨t,?_⟩
  simp only [← map_inv]
  exact t.comp continuous_inv

lemma cont_proj : Continuous (proj : MGL n R →* G) :=
  embedding_gauge.isInducing.continuous_iff.mpr (continuous_pi cont_mg)

variable [Finite E]

public lemma compact_bounded (m : ℤ) : IsCompact {j : G | (gauge j).Bounded m} := by
  classical
  let := Fintype.ofFinite E
  have : ProperSpace R := FiniteDimensional.proper ℚ_[p] _
  let C := Laurent.radius p ((-m : ℤ) : WithTop ℤ)
  have hC : 0 ≤ C := by unfold C; rw [Laurent.radius_coe]; positivity
  let U : Set (Matrix (Fin n) (Fin n) R) := {x | ∀ i j, x i j ∈ Metric.closedBall 0 C}
  have h : IsCompact U := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  suffices eq : proj '' (Units.embedProduct _ ⁻¹'
      U ×ˢ (MulOpposite.unop ⁻¹' U)) = {x : G | (gauge x).Bounded m} by
    rw [← eq]
    exact (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr h))).image cont_proj
  refine Eq.trans ?_ (image_preimage_eq _ bij_proj.surjective)
  congr 1
  ext x
  have aux (x : MGL n R) :
      x.val ∈ U ↔ ((gauge (proj x)).matrix).Fil (-m) := by
    have a (r : R) : r ∈ Metric.closedBall 0 C ↔ ∀ e, (r.val e).Fil (-m) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      change ‖r.val‖ ≤ C ↔ _
      simp_rw [Laurent.fil_iff_norm_le, pi_norm_le_iff_of_nonneg hC]
      rfl
    exact ⟨fun h e i j => (a _).mp (h i j) e,
      fun h i j => (a _).mpr fun e => h e i j⟩
  change (x.val ∈ U ∧ (x⁻¹).val ∈ U) ↔ (gauge (proj x)).Bounded m
  rw [aux,aux,map_inv,map_inv]
  rfl

lemma unit_compact : IsCompact (unit p k n σ : Set G) := by
  convert compact_bounded (p := p) (k := k) (n := n) (σ := σ) 0 using 1
  ext x
  exact mem_unit

lemma unit_open : IsOpen (unit p k n σ : Set G) := by
  have f : IsOpen {x : G | (gauge x).matrix.Fil (-0)} := by
    simp only [MatFamily.Fil,ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ =>
        (Laurent.isOpen_fil _).preimage (continuous_entry _ _ _)
  convert f.inter (f.preimage continuous_inv) using 1
  ext x
  change x ∈ unit .. ↔ _ ∧ (gauge x⁻¹).matrix.Fil _
  rw [mem_unit,map_inv]
  rfl

lemma lc : LocallyCompactSpace G :=
  unit_compact.locallyCompactSpace_of_mem_nhds_of_group
    (unit_open.mem_nhds (unit _ _ _ _).one_mem)

open TopologicalSpace

lemma sc : SecondCountableTopology G := by
  classical
  let := Fintype.ofFinite E
  have : ProperSpace R := FiniteDimensional.proper ℚ_[p] _
  have : SecondCountableTopology R := by infer_instance
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → R))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : MetrizableSpace (Matrix (Fin n) (Fin n) L) :=
    inferInstanceAs (MetrizableSpace (Fin n → Fin n → L))
  have : MetrizableSpace (Matrix (Fin n) (Fin n) L)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.metrizableSpace
  have : MetrizableSpace (GL (Fin n) L) := Units.isEmbedding_embedProduct.metrizableSpace
  have : SecondCountableTopology (MGL n R) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : MetrizableSpace G := embedding_gauge.metrizableSpace
  have : SeparableSpace G := bij_proj.surjective.denseRange.separableSpace cont_proj
  let := metrizableSpaceMetric G
  exact UniformSpace.secondCountable_of_separable G

section

variable {I : Type} {A : Type} [CommRing A] {D : I → Type} [∀ i, Field (D i)]
    (e : A ≃+* ∀ i, D i)

def crt : MGL n A →* ∀ i, MGL n (D i) :=
  MonoidHom.pi fun i => mg ((Pi.evalRingHom _ i).comp e.toRingHom)

lemma bij_crt : Function.Bijective (crt (n := n) e) := by
  constructor
  · intro x y h
    ext t s
    exact e.injective (funext fun i => congrArg (fun z => (z i).val t s) h)
  intro g
  obtain ⟨x,hx⟩ := liftGL (fun i => (Pi.evalRingHom D i).comp e.toRingHom)
    (fun _ _ h => e.injective (funext h)) g
    (fun t s => ⟨e.symm _,congrFun (e.apply_symm_apply _)⟩)
    (fun t s => ⟨e.symm _,congrFun (e.apply_symm_apply _)⟩)
  exact ⟨x,funext hx⟩

end

open MeasureTheory MeasureTheory.Measure

lemma unimod {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H]
    {I : Type} [Finite I] {D : I → Type} [∀ i, Field (D i)]
    (e : (∀ i, MGL n (D i)) ≃* H) : Unimodular H := by
  classical
  have h : modularCharacter.comp e.toMonoidHom = 1 := by
    apply MonoidHom.pi_ext
    intro i x
    let s : MGL n (D i) →* ∀ j, MGL n (D j) := {
      toFun := Pi.mulSingle (M := fun j => MGL n (D j)) i
      map_one' := Pi.mulSingle_one (M := fun j => MGL n (D j)) i
      map_mul' := Pi.mulSingle_mul (f := fun j => MGL n (D j)) i }
    let f := e.toMonoidHom.comp s
    apply MGL.characters_eq_of_scalar (modularCharacter.comp f) 1 _ x
    intro y
    apply modularCharacter_of_central
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    change e _ * _ = _ * e _
    rw [← map_mul,← map_mul]
    apply congrArg
    funext j
    rw [Pi.mul_apply,Pi.mul_apply]
    rw [show ∀ a, s a = Pi.mulSingle i a from fun _ => rfl]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.mulSingle_eq_same]
      exact Matrix.GeneralLinearGroup.scalar_commute _ _
    · rw [Pi.mulSingle_eq_of_ne hj,one_mul,mul_one]
  exact ⟨fun x => by obtain ⟨x,rfl⟩ := e.surjective x; exact DFunLike.congr_fun h x⟩

lemma uni [LocallyCompactSpace G] : Unimodular G := by
  have : IsReduced R := ⟨fun x hx => Subtype.ext (funext fun i =>
    (hx.map (ev i)).eq_zero)⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite ℚ_[p] _
  let h := (IsArtinianRing.equivPi R).toRingEquiv
  let (i : MaximalSpectrum R) : Field (R ⧸ i.asIdeal) := Ideal.Quotient.field _
  exact unimod ((MulEquiv.ofBijective _
    (bij_crt (D := fun i : MaximalSpectrum R => R ⧸ i.asIdeal) h)).symm.trans
    (MulEquiv.ofBijective _ bij_proj))

lemma valid : Valid p k n σ := by
  have : LocallyCompactSpace G := lc
  have : Unimodular G := uni
  have : SecondCountableTopology G := sc
  have ne : (interior (unit p k n σ : Set G)).Nonempty := by
    rw [unit_open.interior_eq]
    exact ⟨1,Subgroup.one_mem _⟩
  let K : PositiveCompacts G := ⟨⟨_,unit_compact⟩,ne⟩
  have h := normalized_of_exists p k n σ
    ⟨haarMeasure K,inferInstance,haarMeasure_self (K₀ := K)⟩
  have := h.1
  exact ⟨⟨unit_compact,unit_open⟩,h.2,lc,sc,h.1,Unimodular.right _⟩

public theorem allValid : AllValid where
  valid _ _ _ _ _ _ _ _ _ _ := valid

public theorem haveValid : HaveValid where
  valid _ _ _ _ _ _ _ _ _ _ := valid

end OAI.NumberTheory.Langlands.LatticeModifications.J
