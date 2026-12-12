module

public import OAI.NumberTheory.Transcendence.Groups.Root.Diagonal
public import OAI.NumberTheory.Transcendence.Groups.Root.Finite
public import OAI.NumberTheory.Transcendence.Groups.Root.Reflection
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Reflection combinatorics

We want a rational functional on the cocharacter lattice separating a given
element from a given subgroup modulo integers. We assume the subgroup
contains all coroots and arrange the functional to be dominant.

Choose positives using a regular grading. Its orbit under simple reflections
is finite, by diagonalization. This yields dominance by maximization.
Averaging over this orbit will also let us deduce *bounded* depth of the
weights in a highest weight module, given invariance.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {χ ψ : T →* ℂˣ} {h : cocharacters T}

lemma finite_roots (hle : T ≤ L) : {χ : T →* ℂˣ | IsRoot L χ}.Finite := by
  have : {χ | adjWeight hle χ ≠ ⊥}.Finite := finite_charWeight _
  refine this.subset (fun χ hr he => ?_)
  obtain ⟨e,hne,hw⟩ := hr.exists_ne
  have hm := (mem_adjWeight hle χ ⟨e,hw.mem⟩).mpr hw
  rw [he,Submodule.mem_bot] at hm
  exact hne (congrArg Subtype.val hm)

open Filter in
private lemma avoid {A I : Type} [AddCommGroup A] (f : I → A →+ ℂ)
    (s : Set I) (hs : s.Finite) (h : ∀ i ∈ s, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s _ hs ih =>
    obtain ⟨x,hx⟩ := ih (fun i hi => h i (Set.mem_insert_of_mem _ hi))
    obtain ⟨y,hy⟩ := h j (Set.mem_insert _ _)
    suffices ∀ᶠ m : ℤ in cofinite, ∀ i ∈ insert j s, f i (x + m • y) ≠ 0 from
      this.exists.imp' (fun m => x + m • y) (fun _ => id)
    rw [(hs.insert j).eventually_all]
    intro i hi
    simp only [map_add,map_zsmul,zsmul_eq_mul]
    by_cases h0 : f i y = 0
    · have : f i x ≠ 0 := (Set.mem_insert_iff.mp hi).elim
        (fun e => (hy (e ▸ h0)).elim) (hx i)
      exact Eventually.of_forall (fun m => by rw [h0,mul_zero,add_zero]; exact this)
    · rw [eventually_cofinite]
      simp only [not_not, ne_eq]
      refine Set.Subsingleton.finite (fun a ha b hb => Int.cast_injective (α := ℂ) ?_)
      change f i x + _ = 0 at ha hb
      exact mul_right_cancel₀ h0 (add_left_cancel (ha.trans hb.symm))

/-- A choice of regular grading of the Lie algebra. -/
structure Chamber (L T : Subgroup (GL n ℂ)) extends Base L T where
  z : cocharacters T
  reg {χ : T →* ℂˣ} (hr : IsRoot L χ) : diff χ (incl z) ≠ 0

lemma Base.exists_chamber [TorusTheory] (b : Base L T) : Nonempty (Chamber L T) := by
  obtain ⟨z,hz⟩ := avoid (fun χ => (diff χ).toAddMonoidHom.comp incl) _
    (finite_roots b.torus.le) (fun χ hr => by
      obtain ⟨h,hh⟩ := b.exists_coroot hr
      exact ⟨h, fun e => two_ne_zero ((b.diff_coroot hh).symm.trans e)⟩)
  exact ⟨⟨b,z,hz _⟩⟩

abbrev Weight (T : Subgroup (GL n ℂ)) := Module.Dual ℂ (lieOf T)

def mirror (χ : T →* ℂˣ) (h : cocharacters T) (y : lieOf T) : lieOf T :=
  y - diff χ y • incl h

def dualMirror (χ : T →* ℂˣ) (h : cocharacters T) (η : Weight T) : Weight T :=
  η - η (incl h) • diff χ

lemma eval_mirror (χ : T →* ℂˣ) (h : cocharacters T) (η : Weight T) (y : lieOf T) :
    η (mirror χ h y) = dualMirror χ h η y := by
  simp [mirror,dualMirror,mul_comm]

lemma diff_mirror (b : Base L T) (hh : IsCoroot L χ h) (y : lieOf T) :
    diff χ (mirror χ h y) = - diff χ y := by
  rw [mirror,map_sub,map_smul,b.diff_coroot hh,smul_eq_mul]
  ring

lemma mirror_mirror (b : Base L T) (hh : IsCoroot L χ h) (y : lieOf T) :
    mirror χ h (mirror χ h y) = y := by
  rw [mirror,diff_mirror b hh,mirror,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma finite_conj (ht : IsTorus T) (x : Matrix n n ℂ) :
    {y : lieOf T | ∃ g, action g x = y.val}.Finite := by
  obtain ⟨b,c,-,-,hb⟩ := ht.diagonalizable.weight_basis
  refine Set.Finite.of_finite_image (f := fun y i => charLieDeriv (c i) y) ?_
    (fun y _ z _ e => Subtype.ext (matrix_ext_basis b (fun i => by
      rw [hb,hb]
      congr 1
      exact congrFun e i)))
  refine (Set.Finite.pi' (fun _ => Module.End.finite_hasEigenvalue (toLin' x))).subset ?_
  rintro _ ⟨y,⟨g,hg⟩,rfl⟩ i
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (g⁻¹).val *ᵥ b i)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h => ?_⟩
  · rw [toLin'_apply, mulVec_mulVec, ← mulVec_smul, ← hb, ← hg,
      mulVec_mulVec, action, ← mul_assoc, Units.inv_mul_cancel_left]
  · exact b.ne_zero i (by
      rw [← one_mulVec (b i), ← Units.mul_inv g, ← mulVec_mulVec,h,mulVec_zero])

namespace Chamber

variable (C : Chamber L T)

def level (η : Weight T) : ℝ := (η (incl C.z)).re

lemma level_add (η θ : Weight T) : C.level (η + θ) = C.level η + C.level θ := rfl

def height (χ : T →* ℂˣ) : ℝ := C.level (diff χ)

lemma height_one : C.height 1 = 0 := by simp [height,level,diff_one]

lemma height_mul (hm : Regular χ) (hn : Regular ψ) :
    C.height (χ * ψ) = C.height χ + C.height ψ := by
  rw [height,diff_mul hm hn]; rfl

lemma height_inv (hm : Regular χ) : C.height χ⁻¹ = - C.height χ := by
  rw [height,diff_inv hm]; rfl

structure Positive (χ : T →* ℂˣ) : Prop extends IsRoot L χ where
  pos : 0 < C.height χ

structure Simple (χ : T →* ℂˣ) : Prop extends C.Positive χ where
  indec {α β} (ha : C.Positive α) (hb : C.Positive β) : χ ≠ α * β

lemma height_ne_zero (hr : IsRoot L χ) : C.height χ ≠ 0 := by
  obtain ⟨i,hi⟩ := diff_int C.torus.toIsTorus hr.regular C.z
  have hn := C.reg hr
  rw [height,level,hi]
  simpa [hi] using hn

variable {C}

lemma Positive.one_le (hp : C.Positive χ) : 1 ≤ C.height χ := by
  obtain ⟨i,hi⟩ := diff_int C.torus.toIsTorus hp.regular C.z
  have he : C.height χ = i := by simp [height,level,hi]
  have h := hp.pos
  rw [he] at h ⊢
  exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast h : 0 < i))

variable (C)

/-- Vanishing locus of positive roots in Lie T. -/
def CommonZero (y : lieOf T) : Prop := ∀ {χ}, C.Positive χ → diff χ y = 0

lemma commonZero_of_simple {y : lieOf T}
    (h : ∀ {χ}, C.Simple χ → diff χ y = 0) : C.CommonZero y := by
  by_contra! hn
  let s := {χ | C.Positive χ ∧ diff χ y ≠ 0}
  have hs : s.Finite := (finite_roots C.torus.le).subset fun _ hx => hx.1.toIsRoot
  have hne : s.Nonempty := by
    by_contra he
    exact hn (fun {χ} hp => by_contra fun h0 => he ⟨χ,hp,h0⟩)
  obtain ⟨χ,⟨hp,hn⟩,hmin⟩ := Set.exists_min_image s C.height hs hne
  apply hn
  apply h
  refine ⟨hp, fun {α β} ha hb he => ?_⟩
  have halt : C.height α < C.height χ := by
    rw [he,C.height_mul ha.regular hb.regular]
    exact lt_add_of_pos_right _ hb.pos
  have hblt : C.height β < C.height χ := by
    rw [he,C.height_mul ha.regular hb.regular]
    exact lt_add_of_pos_left _ ha.pos
  have ha0 : diff α y = 0 := by_contra fun h0 => halt.not_ge (hmin α ⟨ha,h0⟩)
  have hb0 : diff β y = 0 := by_contra fun h0 => hblt.not_ge (hmin β ⟨hb,h0⟩)
  exact hn (by rw [he,diff_mul ha.regular hb.regular,LinearMap.add_apply,ha0,hb0,add_zero])

inductive Orbit (C : Chamber L T) : lieOf T → Prop
| start : Orbit C (incl C.z)
| step {χ : T →* ℂˣ} {h : cocharacters T} (hs : C.Simple χ) (hh : IsCoroot L χ h)
    {y : lieOf T} (hy : Orbit C y) : Orbit C (mirror χ h y)

lemma orbit_finite [TorusTheory] : Finite {y // C.Orbit y} := by
  suffices hs : {y | C.Orbit y}.Finite from hs.to_subtype
  refine (finite_conj C.torus.toIsTorus C.z.val).subset ?_
  intro y hy
  change C.Orbit y at hy
  induction hy with
  | start => exact ⟨1, by simp [action]; rfl⟩
  | @step χ h hs hh y _ ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨a,-,ha⟩ := C.reflects hh
    exact ⟨a*g, by rw [action_mul,hg]; exact ha y⟩

lemma orbit_sum [TorusTheory] [Fintype {y // C.Orbit y}] :
    C.CommonZero (∑ y : {y // C.Orbit y}, y.val) := by
  apply C.commonZero_of_simple
  intro χ hs
  obtain ⟨h,hh⟩ := C.exists_coroot hs.toIsRoot
  let f (y : {y // C.Orbit y}) : {y // C.Orbit y} :=
    ⟨mirror χ h y.val,.step hs hh y.prop⟩
  have hi : Involutive f := fun y => Subtype.ext (mirror_mirror C.toBase hh y.val)
  have e := Equiv.sum_comp hi.toPerm (fun y => diff χ y.val)
  change ∑ y : {y // C.Orbit y}, diff χ (mirror χ h y.val) = _ at e
  simp only [diff_mirror C.toBase hh, Finset.sum_neg_distrib] at e
  rw [map_sum]
  linear_combination - e / 2

/-- Bounded depth by the orbit average trick. -/
lemma bounded_depth [TorusTheory] (β : Weight T) (P : Weight T → Prop)
    (hmax : ∀ η, P η → C.level η ≤ C.level β)
    (hfixed : ∀ y, C.CommonZero y → ∀ η, P η → η y = β y)
    (hinv : ∀ {χ h}, C.Simple χ → IsCoroot L χ h → ∀ η, P η → P (dualMirror χ h η)) :
    ∃ N : ℕ, ∀ η, P η → C.level β - C.level η ≤ N := by
  have := C.orbit_finite
  let := Fintype.ofFinite {y // C.Orbit y}
  obtain ⟨N,hN⟩ := exists_nat_ge (∑ y : {y // C.Orbit y}, (C.level β - (β y.val).re))
  have hle (y) (hy : C.Orbit y) (η) (hη : P η) : (η y).re ≤ C.level β := by
    induction hy generalizing η with
    | start => exact hmax η hη
    | step hs hh _ ih => rw [eval_mirror]; exact ih _ (hinv hs hh η hη)
  refine ⟨N, fun η hη => le_trans ?_ hN⟩
  calc
    _ ≤ ∑ y : {y // C.Orbit y}, (C.level β - (η y.val).re) :=
      Finset.single_le_sum (fun y _ => sub_nonneg.mpr (hle _ y.prop η hη))
        (Finset.mem_univ (⟨_,.start⟩ : {y // C.Orbit y}))
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        ← Complex.re_sum, ← Complex.re_sum, ← map_sum, ← map_sum,
        hfixed _ C.orbit_sum η hη]

def Dominant (β : Weight T) : Prop :=
  ∀ {χ h}, C.Simple χ → IsCoroot L χ h → ∃ m : ℕ, β (incl h) = m

end Chamber

lemma diff_mem_ints (ht : IsTorus T) (hr : Regular χ) (x : cocharacters T) :
    diff χ (incl x) ∈ ints := by
  obtain ⟨j,hj⟩ := diff_int ht hr x
  exact ⟨j,hj.symm⟩

structure Detects (D : AddSubgroup (cocharacters T)) (x : cocharacters T)
    (β : Weight T) : Prop where
  separates : β (incl x) ∉ ints
  integral (y) : y ∈ D → β (incl y) ∈ ints
  denom (y : cocharacters T) : ∃ d : ℤ, d ≠ 0 ∧ β (incl (d • y)) ∈ ints

private lemma rat_ints (r : ℚ) :
    (r : ℂ) ∈ ints ↔ (r : AddCircle (1 : ℚ)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  simp_rw [zsmul_one]
  change (∃ i : ℤ, (i : ℂ) = (r : ℂ)) ↔ _
  norm_cast

lemma exists_detects [TorusTheory] (ht : IsTorus T)
    (D : AddSubgroup (cocharacters T)) (x : cocharacters T) (hx : x ∉ D) :
    ∃ β, Detects D x β := by
  obtain ⟨_,_,a,_⟩ := ht.basis
  let := Module.Free.of_basis a
  let q := QuotientAddGroup.mk' D
  obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (show q x ≠ 0 from (QuotientAddGroup.eq_zero_iff _).not.mpr hx)
  let k : ℚ →+ AddCircle (1 : ℚ) := QuotientAddGroup.mk' _
  obtain ⟨f,hf⟩ := Module.projective_lifting_property k.toIntLinearMap
    (AddMonoidHom.comp c q).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  obtain ⟨β,hβ⟩ := extend_form ht
    ((Rat.castHom ℂ).toAddMonoidHom.comp f.toAddMonoidHom)
  change ∀ y, β (incl y) = (f y : ℂ) at hβ
  have eq (y) : β (incl y) ∈ ints ↔ c (q y) = 0 := by
    have he : k (f y) = c (q y) := DFunLike.congr_fun hf y
    rw [hβ,rat_ints,← he]
    rfl
  refine ⟨β,(eq x).not.mpr hc, fun y hy => (eq y).mpr ?_, fun y => ?_⟩
  · rw [show q y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy,map_zero]
  · refine ⟨(f y).den,by exact_mod_cast (f y).den_ne_zero, (f y).num, ?_⟩
    rw [hβ,map_zsmul,zsmul_eq_mul,Int.cast_natCast,Rat.den_mul_eq_num,Rat.cast_intCast]
    rfl

lemma Detects.transfer {D x} {β η : Weight T} (hb : Detects D x β)
    (hc : ∀ y : cocharacters T, β (incl y) - η (incl y) ∈ ints) : Detects D x η := by
  have e (y : cocharacters T) : η (incl y) ∈ ints ↔ β (incl y) ∈ ints := by
    constructor <;> intro h
    · simpa using ints.add_mem (hc y) h
    · simpa using ints.sub_mem h (hc y)
  exact ⟨(e x).not.mpr hb.separates, fun y hy => (e y).mpr (hb.integral _ hy),
    fun y => by simp_rw [e]; exact hb.denom y⟩

lemma Chamber.exists_dominant [TorusTheory] (C : Chamber L T)
    (D : AddSubgroup (cocharacters T)) (hle : corootLattice L T ≤ D)
    (x : cocharacters T) (hx : x ∉ D) :
    ∃ η, Detects D x η ∧ C.Dominant η := by
  obtain ⟨β,hβ⟩ := exists_detects C.torus.toIsTorus D x hx
  let S := Set.range (fun y : {y // C.Orbit y} => (β y.val).re)
  have := C.orbit_finite
  have sf : S.Finite := Set.finite_range _
  let A := {η | Detects D x η ∧ ∀ y, C.Orbit y → (η y).re ∈ S}
  have ha : A.Nonempty := ⟨β,hβ,fun y hy => ⟨⟨y,hy⟩,rfl⟩⟩
  obtain ⟨_,⟨η,⟨hη,hS⟩,rfl⟩,hm⟩ := Set.exists_max_image (C.level '' A) id
    (sf.subset (by rintro _ ⟨η,hη,rfl⟩; exact hη.2 _ .start)) (ha.image _)
  refine ⟨η,hη,?_⟩
  intro χ h hs hh
  obtain ⟨i,hi⟩ := hη.integral h (hle (AddSubgroup.subset_closure ⟨χ,hh⟩))
  change (i : ℂ) = η (incl h) at hi
  have hd : dualMirror χ h η ∈ A := by
    constructor
    · apply hη.transfer
      intro y
      rw [dualMirror,LinearMap.sub_apply,sub_sub_cancel,LinearMap.smul_apply,
        ← hi,Int.cast_smul_eq_zsmul]
      exact ints.zsmul_mem (diff_mem_ints C.torus.toIsTorus hs.regular y) i
    · intro y hy
      rw [← eval_mirror]
      exact hS _ (.step hs hh hy)
  have hn : C.level (dualMirror χ h η) ≤ C.level η :=
    hm _ ⟨_,hd,rfl⟩
  simp [dualMirror,Chamber.level, ← hi,smul_eq_mul] at hn
  have hi0 : 0 ≤ i := by exact_mod_cast (nonneg_of_mul_nonneg_left hn hs.pos)
  exact ⟨i.toNat, by rw [← hi]; exact_mod_cast (Int.toNat_of_nonneg hi0).symm⟩

end OAI.NumberTheory.Transcendence.Groups.Root
