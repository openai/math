module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.FunLike.Equiv

namespace OAI

/-!
# Isomorphisms and tensor products of sign torsors

Signs are `ℤˣ`; a sign torsor `A` has action `(s : ℤˣ) • a` and comparison
`a /ₛ a'`. `A →ₛ B` denotes `SignEquiv A B`, the type of equivariant maps; they are
automatically equivalences. It is itself a sign torsor. Since signs are self-inverse,
this internal hom also works as tensor product: `SignEquiv.pair` is the universal
map, equivariant in both inputs.

See this file for the basic API (in `SignEquiv`); `SignEquiv.of`, `SignEquiv.of₂` and
`SignEquiv.mk₂` let one construct maps. `SignEquiv.ext_at` says that equality may be
checked at a single point.
-/

noncomputable section

@[expose] public section

namespace Yamabe.Fredholm

/-- Equivariant isomorphisms of sign torsors. -/
structure SignEquiv (A B : Type*) [Torsor ℤˣ A] [Torsor ℤˣ B] where
  toFun : A → B
  map_smul' : ∀ (s : ℤˣ) a, toFun (s • a) = s • toFun a

/-- Equivariant isomorphisms of sign torsors. -/
scoped infixr:25 " →ₛ " => SignEquiv

variable {A B C D : Type*} [Torsor ℤˣ A] [Torsor ℤˣ B] [Torsor ℤˣ C] [Torsor ℤˣ D]

theorem sign_inv_self (s : ℤˣ) : s⁻¹ = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

theorem sdiv_comm (a b : A) : a /ₛ b = b /ₛ a := by
  rw [← sign_inv_self (a /ₛ b), inv_sdiv_eq_sdiv_rev]

theorem sdiv_smul_right (a b : A) (s : ℤˣ) :
    a /ₛ (s • b) = s * (a /ₛ b) := by
  rw [sdiv_comm, smul_sdiv_assoc, sdiv_comm b a]

namespace SignEquiv

instance : FunLike (A →ₛ B) A B where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f,_⟩ ⟨g,_⟩ (h : f = g)
    cases h
    rfl

@[ext]
theorem ext {f g : A →ₛ B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem mk_apply {f : A → B} {h} {a : A} : mk f h a = f a := rfl

@[simp]
theorem map_smul (f : A →ₛ B) (s : ℤˣ) (a : A) :
    f (s • a) = s • f a := f.map_smul' s a

theorem ext_at {f g : A →ₛ B} (a : A) (h : f a = g a) : f = g := by
  ext x
  rw [← sdiv_smul x a, map_smul, map_smul, h]

@[simp]
theorem sdiv_apply (f : A →ₛ B) (a x : A) :
    f a /ₛ f x = a /ₛ x := by
  apply smul_right_cancel (f x)
  rw [sdiv_smul, ← map_smul, sdiv_smul]

theorem injective (f : A →ₛ B) : Function.Injective f := by
  intro a b h
  rw [← sdiv_eq_one_iff_eq, ← sdiv_apply f, h, sdiv_self]

@[simp]
theorem apply_injective (f : A →ₛ B) {a b : A} : f a = f b ↔ a = b :=
  f.injective.eq_iff

theorem surjective (f : A →ₛ B) : Function.Surjective f := by
  intro b
  obtain ⟨a⟩ := show Nonempty A from inferInstance
  exact ⟨(b /ₛ f a) • a, by rw [map_smul, sdiv_smul]⟩

theorem bijective (f : A →ₛ B) : Function.Bijective f :=
  ⟨f.injective, f.surjective⟩

variable (A) in
protected def refl : A →ₛ A := ⟨id, fun _ _ => rfl⟩

@[simp] theorem refl_apply (a : A) : SignEquiv.refl A a = a := rfl

protected def trans (f : A →ₛ B) (g : B →ₛ C) : A →ₛ C :=
  ⟨fun a => g (f a), fun s a => by rw [map_smul, map_smul]⟩

@[simp] theorem trans_apply (f : A →ₛ B) (g : B →ₛ C) (a : A) :
    f.trans g a = g (f a) := rfl

protected def symm (f : A →ₛ B) : B →ₛ A :=
  ⟨fun b => (f.surjective b).choose, fun s b => by
    apply f.injective
    rw [map_smul, (f.surjective b).choose_spec, (f.surjective _).choose_spec]⟩

@[simp]
theorem apply_symm_apply (f : A →ₛ B) (b : B) : f (f.symm b) = b :=
  (f.surjective b).choose_spec

@[simp]
theorem symm_apply_apply (f : A →ₛ B) (a : A) : f.symm (f a) = a :=
  f.injective <| apply_symm_apply _ _

@[simp]
theorem symm_symm (f : A →ₛ B) : f.symm.symm = f := by
  ext a
  apply f.symm.injective
  rw [apply_symm_apply, symm_apply_apply]

theorem symm_apply_eq (f : A →ₛ B) {a : A} {b : B} :
    f.symm b = a ↔ b = f a := by rw [← apply_injective f, apply_symm_apply]

theorem eq_symm_apply (f : A →ₛ B) {a : A} {b : B} :
    a = f.symm b ↔ f a = b := by rw [← apply_injective f, apply_symm_apply]

def toEquiv (f : A →ₛ B) : A ≃ B :=
  ⟨f, f.symm, f.symm_apply_apply, f.apply_symm_apply⟩

/-- The unique isomorphism sending `a` to `b`. See also `pair`. -/
def single (a : A) (b : B) : A →ₛ B :=
  ⟨fun x => (x /ₛ a) • b, fun s x => by rw [smul_sdiv_assoc, mul_smul]⟩

protected def actMap (s : ℤˣ) (f : A →ₛ B) : A →ₛ B :=
  ⟨fun a => s • f a, fun t a => by rw [map_smul, ← mul_smul, mul_comm, mul_smul]⟩

instance : Torsor ℤˣ (A →ₛ B) where
  nonempty := ⟨single (Classical.arbitrary _) (Classical.arbitrary _)⟩
  smul := SignEquiv.actMap
  one_smul f := ext fun a => one_smul ℤˣ (f a)
  mul_smul s t f := ext fun a => mul_smul s t (f a)
  sdiv f g := f (Classical.arbitrary A) /ₛ g (Classical.arbitrary A)
  sdiv_smul' _ _ := ext_at (Classical.arbitrary A) (sdiv_smul _ _)
  smul_sdiv' s _ := smul_sdiv s _

@[simp]
theorem smul_apply (s : ℤˣ) (f : A →ₛ B) (a : A) :
    (s • f) a = s • f a := rfl

@[simp]
theorem apply_sdiv (f g : A →ₛ B) (a : A) :
    f a /ₛ g a = f /ₛ g := by
  rw [← eq_smul_iff_sdiv_eq, ← smul_apply, sdiv_smul]

@[simp]
theorem symm_smul (f : A →ₛ B) (s : ℤˣ) :
    (s • f).symm = s • f.symm := by
  ext b
  rw [symm_apply_eq, smul_apply, smul_apply, map_smul, apply_symm_apply]
  rw [← mul_smul, show s * s = 1 by rcases Int.units_eq_one_or s with rfl | rfl <;> rfl,
    one_smul]

/-- Constructor for maps equivariant in both arguments. -/
def mk₂ (f : A → B → C)
    (hl : ∀ (s : ℤˣ) a b, f (s • a) b = s • f a b)
    (hr : ∀ (s : ℤˣ) a b, f a (s • b) = s • f a b) : A →ₛ B →ₛ C :=
  ⟨fun a => ⟨f a, fun s b => hr s a b⟩, fun s a => ext (hl s a)⟩

@[simp]
theorem mk₂_apply {f : A → B → C} {hl hr} (a : A) (b : B) :
    mk₂ f hl hr a b = f a b := rfl

/-- The tensor pairing. `pair a b` maps `a` to `b`. -/
def pair : A →ₛ B →ₛ A →ₛ B :=
  mk₂ single
    (fun s a b => ext fun x => by
      change (x /ₛ (s • a)) • b = s • (x /ₛ a) • b
      rw [sdiv_smul_right, mul_smul])
    (fun s a b => ext fun x => by
      change (x /ₛ a) • s • b = s • (x /ₛ a) • b
      rw [← mul_smul, mul_comm, mul_smul])

theorem pair_apply (a : A) (b : B) (x : A) :
    pair a b x = (x /ₛ a) • b := rfl

@[simp]
theorem pair_self (a : A) (b : B) : pair a b a = b := by
  rw [pair_apply, sdiv_self, one_smul]

@[simp]
theorem pair_map (f : A →ₛ B) (a : A) : pair a (f a) = f :=
  ext_at a (pair_self a (f a))

def flip (f : A →ₛ B →ₛ C) : B →ₛ A →ₛ C :=
  mk₂ (fun b a => f a b) (fun s b a => (f a).map_smul s b)
    (fun s b a => by rw [map_smul, smul_apply])

@[simp]
theorem flip_apply (f : A →ₛ B →ₛ C) (b : B) (a : A) :
    f.flip b a = f a b := rfl

/-- Descend to the tensor product. -/
def tlift (f : A →ₛ B →ₛ C) : (A →ₛ B) →ₛ C :=
  let a := Classical.arbitrary A
  ⟨fun g => f a (g a), fun s g => (f a).map_smul s (g a)⟩

@[simp]
theorem tlift_pair (f : A →ₛ B →ₛ C) (a : A) (b : B) :
    f.tlift (pair a b) = f a b := by
  let x := Classical.arbitrary A
  change f x (pair a b x) = _
  rw [pair_apply, map_smul, sdiv_comm x a, ← smul_apply, ← map_smul, sdiv_smul]

/-- Totalization of a candidate isomorphism on sign torsors.
Intended to be used when equivariance only holds under side conditions. -/
def of (f : A → B) : A →ₛ B :=
  pair (Classical.arbitrary A) (f (Classical.arbitrary A))

theorem of_apply {f : A → B} (h : ∀ (s : ℤˣ) a, f (s • a) = s • f a) (a : A) :
    of f a = f a := by
  rw [of, pair_apply, ← h, sdiv_smul]

def of₂ (f : A → B → C) : A →ₛ B →ₛ C :=
  of (fun a => of (f a))

theorem of₂_apply {f : A → B → C}
    (hl : ∀ (s : ℤˣ) a b, f (s • a) b = s • f a b)
    (hr : ∀ (s : ℤˣ) a b, f a (s • b) = s • f a b)
    (a : A) (b : B) : of₂ f a b = f a b := by
  have h (x : A) (y : B) : of (f x) y = f x y :=
    of_apply (fun s b => hr s x b) y
  rw [of₂, of_apply]
  · exact h a b
  intro s x
  ext y
  rw [smul_apply, h, h, hl]

end SignEquiv

end Yamabe.Fredholm

end

end

end OAI
