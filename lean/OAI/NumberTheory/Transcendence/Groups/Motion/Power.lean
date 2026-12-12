module

public import OAI.NumberTheory.Transcendence.Groups.Motion.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Power density and motion

* Power maps in connected algebraic groups have dense image.
* Consequently, residual motion holds under a bounded index hypothesis.
* In the connected case, motion persists after restricting to finite index.

We prove density directly by working with the filtration by powers of
the augmentation ideal, without needing structure theory. The pullback by
the n-th power map acts by scalars n^d on gr^d. Since the filtration is
separated by Krull intersection, the pullback is injective.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

section

variable {A : Type*} [CommRing A]


private theorem injective_of_scalar [IsDomain A] [IsNoetherianRing A] (I : Ideal A)
    (φ : A →+* A) (hI : I ≠ ⊤) (hφ : ∀ x, φ x - x ∈ I)
    (r : A) (hr : IsUnit r) (h : ∀ x ∈ I, φ x - r * x ∈ I ^ 2) :
    Function.Injective φ := by
  have graded (d : ℕ) : ∀ x ∈ I ^ d, φ x - r ^ d * x ∈ I ^ (d + 1) := by
    induction d with
    | zero => simpa using hφ
    | succ d ih =>
      intro x hx
      rw [pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        have hy' : φ y ∈ I := by simpa using I.add_mem (hφ y) hy
        rw [map_mul, pow_succ r,
          show φ x * φ y - r ^ d * r * (x * y) =
            (φ x - r ^ d * x) * φ y + (r ^ d * x) * (φ y - r * y) by ring]
        apply add_mem
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih x hx) hy'
        · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) (h y hy)
      | add x _ y _ hx hy =>
        rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem hx hy
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  rw [← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]

  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    apply (Submodule.smul_mem_iff_of_isUnit _ (hr.pow d)).mp
    simpa [hx] using graded d x ih

end

variable {X Y : Type} [Preaffine X] [Preaffine Y]

/-- Induction on a coordinate of a product via external products. -/
@[elab_as_elim]
theorem coords_prod_induction {P : coords (X × Y) → Prop}
    (mul : ∀ a : coords X, ∀ b : coords Y, P (regular_fst.pull a * regular_snd.pull b))
    (add : ∀ f g, P f → P g → P (f + g)) (f : coords (X × Y)) : P f := by
  have h : f ∈ regular_fst.pull.range.toSubmodule * regular_snd.pull.range.toSubmodule := by
    rw [Subalgebra.mul_toSubmodule, sup_range_pull_prod]
    trivial
  apply Submodule.mul_induction_on (C := P) h _ add
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact mul a b

private theorem cross_mem_sq {Z : Type} [Preaffine Z] {a a' : Z → X} {b b' : Z → Y}
    (ha : Regular a) (ha' : Regular a') (hb : Regular b) (hb' : Regular b')
    {z : Z} (he : a z = a' z) (hd : b z = b' z)
    (f : coords (X × Y)) :
    (ha.prodMk hb).pull f - (ha.prodMk hb').pull f -
    ((ha'.prodMk hb).pull f - (ha'.prodMk hb').pull f) ∈ RingHom.ker (point z) ^ 2 := by
  induction f using coords_prod_induction with
  | mul u v =>
    have hu : ha.pull u - ha'.pull u ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg u.val he)
    have hv : hb.pull v - hb'.pull v ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg v.val hd)
    have h := Ideal.mul_mem_mul hu hv
    rw [sub_mul, mul_sub, mul_sub] at h
    rw [sq]
    exact h
  | add f g hf hg =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hf hg

section

variable [Group X] [RegularMul X]

private theorem pow_sub_mem_sq (n : ℕ) (f : coords X) (hf : f.val 1 = 0) :
    (regular_id'.pow n).pull f - n * f ∈ RingHom.ker (point (1 : X)) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero,
      show (regular_id'.pow 0).pull f = 0 from Subtype.ext (funext fun x =>
        show f.val (x ^ 0) = 0 by simp [hf])]
    exact zero_mem _
  | succ n ih =>
    have hr : Regular (fun _ : X => (1 : X)) := regular_const
    have h : (regular_id'.pow (n + 1)).pull f - (regular_id'.pow n).pull f - f ∈
        RingHom.ker (point (1 : X)) ^ 2 := by
      convert! cross_mem_sq (regular_id'.pow n) hr regular_id' hr (one_pow n) rfl
        (regular_mul.pull f) using 1
      apply Subtype.ext
      funext x
      change f.val (x ^ (n + 1)) - f.val (x ^ n) - f.val x =
        f.val (x ^ n * x) - f.val (x ^ n * 1) - (f.val (1 * x) - f.val (1 * 1))
      simp [hf, pow_succ]
    rw [Nat.cast_succ, add_mul, one_mul]
    convert! add_mem h ih using 1
    ring

variable [RegularInv X] [ZFiniteType X]

theorem ZConnected.zClosure_range_pow (h : ZConnected (univ : Set X))
    {n : ℕ} (hn : n ≠ 0) : Groups.zClosure (range fun x : X => x ^ n) = univ := by
  have := zIrreducible_univ_iff_isDomain.mp h.zIrreducible_univ
  refine (regular_id'.pow n).injective_pull_iff.mp (injective_of_scalar
    (RingHom.ker (point (1 : X))) (regular_id'.pow n).pull.toRingHom
    (RingHom.ker_ne_top _) ?_ n ?_ (pow_sub_mem_sq n))
  · intro f
    exact sub_eq_zero.mpr (congrArg f.val (one_pow n))
  · rw [← map_natCast (algebraMap ℂ (coords X))]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _

theorem ZConnected.subset_zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    (G : Set X) ⊆ Groups.zClosure ((· ^ n) '' (G : Set X)) := by
  intro x hx
  refine regular_subtype_val.mapsTo_zClosure
    (show MapsTo Subtype.val (range fun x : G => x ^ n) _ from ?_) (x := ⟨x, hx⟩)
    (by rw [h.univ_subgroup.zClosure_range_pow hn]; trivial)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, y.prop, rfl⟩


theorem ZConnected.zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    Groups.zClosure ((· ^ n) '' (G : Set X)) = Groups.zClosure (G : Set X) :=
  Subset.antisymm
    (zClosure_mono (image_subset_iff.mpr fun _ hx => G.pow_mem hx n))
    (zClosure_minimal (h.subset_zClosure_image_pow hn) zClosed_zClosure)

theorem ZConnected.exists_pow_mem {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0)
    {U : Set X} (ho : ZOpen U) (hu : ∃ x ∈ G, x ∈ U) :
    ∃ x ∈ G, x ^ n ∈ U := by
  obtain ⟨x, hx, hx'⟩ := hu
  obtain ⟨_, hy, y, hy', rfl⟩ := zClosure_nonempty.mp
    ⟨x, ho.inter_zClosure ⟨hx', h.subset_zClosure_image_pow hn hx⟩⟩
  exact ⟨y, hy', hy⟩

end

section

variable [Group X] [RegularMul X] [RegularInv X] [Affine X] {G H : Subgroup X}

open scoped Pointwise in
theorem ZConnected.exists_pow_mul_pow (h : ZConnected (G : Set X)) (hc : ZClosed (G : Set X))
    {n : ℕ} (hn : n ≠ 0) {x : X} (hx : x ∈ G) :
    ∃ a ∈ G, ∃ b ∈ G, a ^ n * b ^ n = x := by
  have he := (hc.zConstructible.image (regular_id'.pow n)).mul_self_eq_subgroup
    (image_subset_iff.mpr (fun _ hy => G.pow_mem hy n)) (h.subset_zClosure_image_pow hn)
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := he.symm.subset hx
  exact ⟨a, ha, b, hb, hab⟩

theorem ZClosed.zIdentityComponent_le_of_relIndex
    (hc : ZClosed (G : Set X)) (hf : H.relIndex G ≠ 0) :
    Groups.zIdentityComponent G ≤ H := by
  intro x hx
  let n := (H.relIndex G).factorial
  obtain ⟨a, ha, b, hb, rfl⟩ := (zConnected_zIdentityComponent G).exists_pow_mul_pow
    hc.zIdentityComponent (show n ≠ 0 from Nat.factorial_ne_zero _) hx
  have hp : ∀ c ∈ Groups.zIdentityComponent G, c ^ n ∈ H := fun c hc =>
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hf (Groups.zIdentityComponent_le G hc)
      (fun _ => Nat.dvd_factorial)).1
  exact H.mul_mem (hp a ha) (hp b hb)

theorem ZClosed.relIndex_iff_component
    (hc : ZClosed (G : Set X)) :
    H.relIndex G ≠ 0 ↔ Groups.zIdentityComponent G ≤ H :=
  ⟨hc.zIdentityComponent_le_of_relIndex, fun h =>
    Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩

theorem zOpen_iff_finiteIndex :
    ZOpen (G : Set X) ↔ G.FiniteIndex := by
  refine ⟨ZOpen.finiteIndex, fun h => ?_⟩
  exact zOpen_zIdentityComponent_top.subgroup_mono (zClosed_subgroup_top.zIdentityComponent_le_of_relIndex
    (by simpa using (Subgroup.finiteIndex_iff.mp h)))

end


/-! ## Applications to motion -/

open Matrix MvPolynomial Filter

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}

theorem regular_glValues : Regular (glValues (n := n) (R := ℂ)) := by
  unfold glValues
  fun_prop

theorem ZConnected.exists_aeval_pow_ne_zero (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) (f : MvPolynomial (n × n) ℤ)
    (h : ∃ x ∈ G, aeval (glValues x) f ≠ 0) :
    ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0 := by
  have hr : Regular (fun x : GL n ℂ => aeval (glValues x) f) := by fun_prop
  exact hc.exists_pow_mem hd hr.zOpen_ne_zero h


theorem ResidualBoundedIndex.motion (h : ResidualBoundedIndex G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ))) : Motion G S ρ :=
  h.motion_of_dominant (fun _ => hc.exists_aeval_pow_ne_zero)

theorem Motion.pow (h : Motion G S ρ) (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) :
    Motion G S (fun t => ρ t ^ d) :=
  h.pow_of_dominant d (hc.exists_aeval_pow_ne_zero hd)

theorem Motion.restrict_finiteIndex [Group A] (h : Motion G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, ρ (p, a * b) = ρ (p, a) * ρ (p, b))
    {B : Type} [Group B] (f : B →* A) [f.range.FiniteIndex] :
    Motion G S (fun t : ↥S × B => ρ (t.1, f t.2)) := by
  apply (h.pow hc (Nat.factorial_ne_zero f.range.index)).mono_right
  apply Eventually.of_forall
  intro p a
  obtain ⟨b, hb⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd
    (Subgroup.finiteIndex_iff.mp (by infer_instance : f.range.FiniteIndex)) a
    (fun _ => Nat.dvd_factorial)
  let ρp := MonoidHom.mk' (fun x => ρ (p, x)) (hm p)
  exact ⟨b, (congrArg ρp hb).trans (_root_.map_pow ρp _ _)⟩

end OAI.NumberTheory.Transcendence.Groups
