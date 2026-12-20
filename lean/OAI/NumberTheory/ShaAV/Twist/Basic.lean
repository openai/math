module

public import OAI.NumberTheory.ShaAV.Twist.Action

/-!
# Basic API for actions and twists

Adapted from `ShaFiniteness.Twist.Basic`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K L : Amb} {X Y : Type*} {x y : X}

/-- Inclusion on automorphism groups. -/
def incl (h : F ≤ K) : fixer K →* fixer F :=
  Subgroup.inclusion (fixer_le.mpr h)

@[simp] lemma incl_val (h : F ≤ K) (g : fixer K) : (incl h g).val = g.val := rfl

namespace Action

variable (A : Action F X)

attribute [simp] act_one

@[simp] lemma act_inv_act (g : fixer F) (x : X) :
    A.act g⁻¹ (A.act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] lemma act_act_inv (g : fixer F) (x : X) :
    A.act g (A.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_injective (g : fixer F) : Function.Injective (A.act g) :=
  (Function.LeftInverse.injective <| A.act_inv_act g)

open scoped Classical in
/-- Extension by identity for automorphisms not fixing `F`. -/
def actAll (g : AutC) : X → X :=
  if h : Fixes g F then A.act ⟨g, h⟩ else id

lemma actAll_eq {g : AutC} (h : Fixes g F) : A.actAll g = A.act ⟨g, h⟩ :=
  dif_pos h

@[simp] lemma actAll_val (g : fixer F) : A.actAll g.val = A.act g :=
  A.actAll_eq g.property

lemma rest_act (h : F ≤ K) (g : fixer K) :
    (A.rest h).act g = A.act (incl h g) := rfl

variable {A}

lemma Defined.mono (hx : A.Defined K x) (h : K ≤ L) : A.Defined L x :=
  fun g hg => hx g (hg.mono h)

lemma Defined.act_eq (hx : A.Defined F x) (g : fixer F) : A.act g x = x :=
  hx g g.property

lemma defined_iff : A.Defined F x ↔ ∀ g, A.act g x = x :=
  ⟨Defined.act_eq, fun h g _ => h g⟩

lemma Defined.act_congr (hx : A.Defined K x) {g g' : fixer F}
    (h : ∀ z ∈ K, g.val z = g'.val z) : A.act g x = A.act g' x := by
  apply A.act_injective g⁻¹
  rw [act_inv_act, ← act_mul]
  exact (hx (g⁻¹ * g') (mem_fixer_iff.mpr h)).symm

lemma Defined.act (hx : A.Defined K x) (g : fixer F) :
    A.Defined (K.map g.val.toRingHom.toRatAlgHom) (A.act g x) :=
  fun _ h => by
    rw [← act_mul]
    exact hx.act_congr fun z hz => h _ ⟨z,hz,rfl⟩

lemma Defined.smooth [NumberField K] (hx : A.Defined K x) : A.Smooth x :=
  ⟨K, inferInstance, hx⟩

lemma Smooth.act (hx : A.Smooth x) (g : fixer F) : A.Smooth (A.act g x) := by
  obtain ⟨K, _, h⟩ := hx
  exact (h.act g).smooth

lemma Smooth.alg (hx : A.Smooth x) : A.Defined alg x := by
  obtain ⟨K, _, h⟩ := hx
  exact h.mono (le_alg _)

lemma exists_common {ι : Type*} [Finite ι] (x : ι → X) (h : ∀ i, A.Smooth (x i)) :
    ∃ K : Amb, NumberField K ∧ ∀ i, A.Defined K (x i) := by
  choose K hK hd using h
  exact ⟨⨆ i, K i, inferInstance, fun i => (hd i).mono (le_iSup K i)⟩

lemma Defined.rest (hx : A.Defined L x) (h : F ≤ K) : (A.rest h).Defined L x :=
  fun g hg => hx (incl h g) hg

lemma Smooth.rest (hx : A.Smooth x) (h : F ≤ K) : (A.rest h).Smooth x := by
  obtain ⟨_, _, h'⟩ := hx
  exact (h'.rest h).smooth

lemma defined_rest_iff (h : F ≤ K) : (A.rest h).Defined L x ↔ A.Defined (K ⊔ L) x :=
  ⟨fun hx g hg => hx ⟨g.val, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
    fun hx g hg => hx (incl h g) (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma smooth_rest_iff [NumberField K] (h : F ≤ K) :
    (A.rest h).Smooth x ↔ A.Smooth x := by
  refine ⟨?_, fun hx => hx.rest h⟩
  rintro ⟨_, _, hx⟩
  exact ((defined_rest_iff h).mp hx).smooth

lemma Defined.map (hx : A.Defined K x) {B : Action F Y} (f : X → Y)
    (hf : ∀ g z, f (A.act g z) = B.act g (f z)) : B.Defined K (f x) :=
  fun g hg => by rw [← hf, hx g hg]

lemma Smooth.map (hx : A.Smooth x) {B : Action F Y} (f : X → Y)
    (hf : ∀ g z, f (A.act g z) = B.act g (f z)) : B.Smooth (f x) := by
  obtain ⟨_, _, hx⟩ := hx
  exact (hx.map f hf).smooth

end Action

variable [AddCommGroup X] (A : GAction F X)

namespace GAction

@[simp] lemma actHom_apply (g : fixer F) (x : X) : A.actHom g x = A.act g x := rfl

@[simp] lemma act_zero (g : fixer F) : A.act g 0 = 0 := (A.actHom g).map_zero

lemma act_neg (g : fixer F) (x : X) : A.act g (-x) = -A.act g x := (A.actHom g).map_neg _

lemma act_sub (g : fixer F) (x y : X) :
    A.act g (x-y) = A.act g x - A.act g y :=
  (A.actHom g).map_sub _ _

lemma act_nsmul (g : fixer F) (n : ℕ) (x : X) : A.act g (n • x) = n • A.act g x :=
  map_nsmul (A.actHom g) _ _

lemma act_zsmul (g : fixer F) (n : ℤ) (x : X) : A.act g (n • x) = n • A.act g x :=
  map_zsmul (A.actHom g) _ _

lemma defined_zero (K : Amb) : A.Defined K 0 :=
  fun g _ => A.act_zero g

/-- Subgroup of points defined over the composite `F ⊔ K`. -/
def fixed (K : Amb) : AddSubgroup X where
  carrier := {x | A.Defined K x}
  add_mem' hx hy g hg := by rw [act_add, hx g hg, hy g hg]
  zero_mem' := A.defined_zero K
  neg_mem' hx g hg := by rw [act_neg, hx g hg]

lemma smooth_zero : A.Smooth 0 := (A.defined_zero ⊥).smooth

end GAction

variable {A}

namespace Action

lemma Defined.add (hx : A.Defined K x) (hy : A.Defined K y) : A.Defined K (x + y) :=
  (A.fixed K).add_mem hx hy

lemma Defined.neg (hx : A.Defined K x) : A.Defined K (-x) :=
  (A.fixed K).neg_mem hx

lemma Defined.sub (hx : A.Defined K x) (hy : A.Defined K y) : A.Defined K (x - y) :=
  (A.fixed K).sub_mem hx hy

lemma Defined.nsmul (hx : A.Defined K x) (n : ℕ) : A.Defined K (n • x) :=
  (A.fixed K).nsmul_mem hx n

lemma Defined.zsmul (hx : A.Defined K x) (n : ℤ) : A.Defined K (n • x) :=
  (A.fixed K).zsmul_mem hx n

lemma Smooth.add (hx : A.Smooth x) (hy : A.Smooth y) : A.Smooth (x + y) := by
  obtain ⟨K, _, hx⟩ := hx
  obtain ⟨L, _, hy⟩ := hy
  exact ((hx.mono le_sup_left).add (hy.mono le_sup_right)).smooth

lemma Smooth.neg (hx : A.Smooth x) : A.Smooth (-x) := by
  obtain ⟨_, _, hx⟩ := hx
  exact hx.neg.smooth

lemma Smooth.sub (hx : A.Smooth x) (hy : A.Smooth y) : A.Smooth (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Smooth.nsmul (hx : A.Smooth x) (n : ℕ) : A.Smooth (n • x) :=
  hx.map _ (fun g x => (A.act_nsmul g n x).symm)

lemma Smooth.zsmul (hx : A.Smooth x) (n : ℤ) : A.Smooth (n • x) :=
  hx.map _ (fun g x => (A.act_zsmul g n x).symm)

end Action

namespace Twist

variable (T : Twist A) {p : Nat.Primes}

lemma act_apply (g : fixer F) (x : X) : T.act g x = T.coc g + A.act g x := by
  simpa only [zero_add, coc] using T.act_add_auto g 0 x

lemma coc_mul (g h : fixer F) : T.coc (g*h) = T.coc g + A.act g (T.coc h) :=
  (T.act_mul g h 0).trans (T.act_apply g _)

@[simp] lemma coc_one : T.coc 1 = 0 := T.act_one 0

lemma act_sub_auto (g : fixer F) (x y : X) :
    T.act g (x-y) = T.act g x - A.act g y := by
  rw [sub_eq_add_neg, act_add_auto, A.act_neg, sub_eq_add_neg]

lemma sub_act (g : fixer F) (x y : X) :
    T.act g x - T.act g y = A.act g (x-y) := by
  rw [act_apply, act_apply, A.act_sub]
  abel

lemma defined_iff (h : T.Defined K 0) : T.Defined K x ↔ A.Defined K x :=
  forall_congr' fun g => forall_congr' fun hg => by
    rw [act_apply, show T.coc g = 0 from h g hg, zero_add]

lemma smooth_iff : T.Smooth x ↔ A.Smooth x := by
  obtain ⟨K, _, h⟩ := T.smooth_zero
  constructor
  · rintro ⟨L, _, hx⟩
    exact ((T.defined_iff (h.mono le_sup_left)).mp (hx.mono le_sup_right)).smooth
  · rintro ⟨L, _, hx⟩
    exact ((T.defined_iff (h.mono le_sup_left)).mpr (hx.mono le_sup_right)).smooth

lemma coc_smooth (g : fixer F) : A.Smooth (T.coc g) :=
  T.smooth_iff.mp (T.smooth_zero.act g)

lemma ctr_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : T.ctr e = T.ctr e' := by
  simpa only [Action.act_one] using T.cov e e' 1 (fun z => (h z).symm)

end Twist

namespace Action

variable {T : Twist A}

lemma Defined.add_auto (hx : T.Defined K x) (hy : A.Defined K y) :
    T.Defined K (x + y) :=
  fun g hg => by rw [T.act_add_auto, hx g hg, hy g hg]

lemma Defined.sub_auto (hx : T.Defined K x) (hy : A.Defined K y) :
    T.Defined K (x - y) :=
  fun g hg => by rw [T.act_sub_auto, hx g hg, hy g hg]

lemma Defined.sub_twist (hx : T.Defined K x) (hy : T.Defined K y) :
    A.Defined K (x - y) :=
  fun g hg => by rw [← T.sub_act, hx g hg, hy g hg]

end Action

end SAV
