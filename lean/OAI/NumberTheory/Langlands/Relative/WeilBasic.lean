module

public import OAI.NumberTheory.Langlands.CFT.CohomologyBasic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Relative cohomology classes for constructing Weil groups

Here "relative" refers to a level in a tower of fields; the cohomology
is ordinary group cohomology, not cohomology of pairs.

Fix a surjection of groups `p : E → G`, an action `ρ` of `G` on a
commutative group `A`, and a hom `ψ` from `ker p` to `A` which respects
conjugation by `E` (using the action through `p`).

We get a canonical class in H²(G,A) measuring this extension along `ψ`:
given by the cocycle `ψ(s g * s h / s (g*h))` for a section `s`.

This setup lets us talk simultaneously about:

* extension groups representing classes (ψ bijective)
* absolute Weil groups (ψ surjective)
* a group we want to map into a Weil group, e.g., at a place.
-/

public section

noncomputable section

open OAI.NumberTheory.Langlands.CFT

namespace OAI.NumberTheory.Langlands

/-- Data defining a relative class. We use total functions for convenience;
the value of `ψ` away from the kernel is irrelevant. -/
structure Relative {E G A : Type} [Group E] [Group G] [CommGroup A]
    (p : E →* G) (ρ : Act G A) where
  surj : Function.Surjective p
  ψ : E → A
  mul {x y} (hx : p x = 1) (hy : p y = 1) : ψ (x * y) = ψ x * ψ y
  conj (x) {y} (hy : p y = 1) : ψ (x * y / x) = ρ (p x) (ψ y)

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Relative

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)

@[simp] theorem one : R.ψ 1 = 1 :=
  mul_left_cancel ((R.mul (map_one _) (map_one _)).symm.trans (by simp))

theorem div {x y} (hx : p x = 1) (hy : p y = 1) :
    R.ψ (x / y) = R.ψ x / R.ψ y := by
  rw [eq_div_iff_mul_eq', ← R.mul (by rw [map_div, hx, hy, div_self']) hy, div_mul_cancel]

/-- The hom on the kernel. -/
@[expose] def kerHom : p.ker →* A where
  toFun x := R.ψ x
  map_one' := R.one
  map_mul' x y := R.mul x.prop y.prop

/-- Surjective on the kernel. -/
@[expose] def Onto : Prop := ∀ a, ∃ x, p x = 1 ∧ R.ψ x = a

theorem ratio_trans {x y z} (hxy : p x = p y) (hyz : p y = p z) :
    R.ψ (x / y) * R.ψ (y / z) = R.ψ (x / z) := by
  rw [← R.mul (by simp [hxy]) (by simp [hyz]), div_mul_div_cancel]

theorem ratio_mul_left (x) {y y'} (hy : p y = p y') :
    R.ψ (x * y / (x * y')) = ρ (p x) (R.ψ (y / y')) := by
  rw [← R.conj x (by simp [hy])]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem ratio_mul {x x' y y'} (hx : p x = p x') (hy : p y = p y') :
    R.ψ (x * y / (x' * y')) = R.ψ (x / x') * ρ (p x) (R.ψ (y / y')) := by
  rw [← R.ratio_trans (y := x * y') (by simp [hy]) (by simp [hx]), R.ratio_mul_left x hy,
    mul_div_mul_right_eq_div, mul_comm]

/-- Representative cocycle of a section. -/
def cocycle (s : G → E) (hs : ∀ g, p (s g) = g) : Z2 ρ :=
  ⟨fun g h => R.ψ (s g * s h / s (g * h)), by
    intro g h i
    calc
      _ = R.ψ (s g * s h * s i / s (g * h * i)) := by
          rw [← R.ratio_trans (y := s (g * h) * s i) (by simp [hs]) (by simp [hs]),
            mul_div_mul_right_eq_div]
      _ = _ := by
          rw [mul_assoc, mul_assoc,
            ← R.ratio_trans (y := s g * s (h * i)) (by simp [hs]) (by simp [hs]),
            R.ratio_mul_left _ (by simp [hs]), hs]⟩

theorem cocycle_val (s : G → E) (hs : ∀ g, p (s g) = g) (g h) :
    (R.cocycle s hs).val g h = R.ψ (s g * s h / s (g * h)) := by rfl

/-- A chosen section. -/
def sec (g : G) : E := (R.surj g).choose

@[simp] theorem sec_spec (g) : p (R.sec g) = g := (R.surj g).choose_spec

/-- The relative cohomology class. -/
def cls : H2 ρ := H2.mk ρ (R.cocycle R.sec R.sec_spec)

/-- Comparing section representatives. -/
theorem cocycle_change (s : G → E) (hs : ∀ g, p (s g) = g)
    {g h} {x y z} (hx : p x = g) (hy : p y = h) (hz : p z = g * h) :
    R.ψ (x * y / z) =
      R.ψ (x / s g) * ρ g (R.ψ (y / s h)) / R.ψ (z / s (g * h)) *
        (R.cocycle s hs).val g h := by
  rw [cocycle_val, div_mul_eq_mul_div, eq_div_iff_mul_eq',
    R.ratio_trans (by simp [hx, hy, hz]) (by simp [hz, hs])]
  rw [← R.ratio_trans (y := s g * s h) (by simp [hx, hy, hs]) (by simp [hs]),
    R.ratio_mul (by simp [hx, hs]) (by simp [hy, hs]), hx]

theorem mk_cocycle (s : G → E) (hs : ∀ g, p (s g) = g) :
    H2.mk ρ (R.cocycle s hs) = R.cls := by
  have : R.cocycle s hs =
      delta ρ (fun g => R.ψ (s g / R.sec g)) * R.cocycle R.sec R.sec_spec := by
    apply Subtype.ext
    funext g h
    exact R.cocycle_change _ R.sec_spec (hs _) (hs _) (hs _)
  rw [this, map_mul, H2.mk_delta, one_mul, cls]

variable {E' G' A' : Type} [Group E'] [Group G'] [CommGroup A']
  {p' : E' →* G'} {ρ' : Act G' A'} (R' : Relative p' ρ')

/-- Naturality along a map of extensions. -/
theorem cls_natural (f : G →* G') (φ : E →* E')
    {B : Type} [CommGroup B] (τ : Act G B)
    (i : A →* B) (i' : A' →* B)
    (hi : Equivariant ρ τ (.id _) i) (hi' : Equivariant ρ' τ f i')
    (hp : ∀ x, p' (φ x) = f (p x))
    (hc : ∀ x, p x = 1 → i (R.ψ x) = i' (R'.ψ (φ x))) :
    H2.map ρ τ _ i hi R.cls = H2.map ρ' τ f i' hi' R'.cls := by
  have : zmap ρ τ _ i hi (R.cocycle _ R.sec_spec) =
      delta τ (fun g => i' (R'.ψ (φ (R.sec g) / R'.sec (f g)))) *
        zmap ρ' τ f i' hi' (R'.cocycle _ R'.sec_spec) := by
    apply Subtype.ext
    funext g h
    have eq (g) : p' (φ (R.sec g)) = f g := by rw [hp, sec_spec]
    change i (R.ψ (R.sec g * R.sec h / R.sec (g * h))) = _
    rw [hc _ (by simp), map_div, map_mul,
      R'.cocycle_change _ R'.sec_spec (eq g) (eq h) (by rw [eq, map_mul]), map_mul, map_div,
      map_mul, hi', ← map_mul f]
    rfl
  rw [cls, cls, H2.map_mk, H2.map_mk, this, map_mul, H2.mk_delta, one_mul]

theorem cls_map (f : G →* G') (φ : E →* E')
    (i : A' →* A) (hi : Equivariant ρ' ρ f i) (hp : ∀ x, p' (φ x) = f (p x))
    (hc : ∀ x, p x = 1 → R.ψ x = i (R'.ψ (φ x))) :
    R.cls = H2.map ρ' ρ f i hi R'.cls := by
  rw [← R.cls_natural R' f φ ρ (.id _) i (by intro _ _; rfl) hi hp hc, H2.map_id]

/-- Injective on the kernel. -/
@[expose] def Faithful : Prop := ∀ x, p x = 1 → R.ψ x = 1 → x = 1

theorem Onto.exists_ratio {R : Relative p ρ} (h : R.Onto) (y : E) (a : A) :
    ∃ x, p x = p y ∧ R.ψ (x / y) = a := by
  obtain ⟨z, hz, rfl⟩ := h a
  exact ⟨z * y, by rw [map_mul, hz, one_mul], by rw [mul_div_cancel_right]⟩

end OAI.NumberTheory.Langlands.Relative

/-! ## Lifting from equality of relative classes -/

namespace OAI.NumberTheory.Langlands.Relative

open CFT

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)
variable {E' G' A' : Type} [Group E'] [Group G'] [CommGroup A']
  {p' : E' →* G'} {ρ' : Act G' A'} (R' : Relative p' ρ')
variable (f : G →* G') (i : A →* A')

/-- Map of extensions modulo the kernel of the target class map. -/
structure Approx (F : E → E') : Prop where
  proj (x) : p' (F x) = f (p x)
  psi (x) (hx : p x = 1) : R'.ψ (F x) = i (R.ψ x)
  mul (x y) : R'.ψ (F x * F y / F (x * y)) = 1

theorem exists_approx
    (hi : Equivariant ρ (ρ'.comp f) (.id _) i)
    (honto : R'.Onto)
    (he : H2.map ρ _ _ i hi R.cls =
      H2.map ρ' (ρ'.comp f) f (.id _) (by intro _ _; rfl) R'.cls) :
    ∃ F, R.Approx R' f i F := by
  rw [← R.mk_cocycle _ R.sec_spec, ← R'.mk_cocycle _ R'.sec_spec,
    H2.map_mk, H2.map_mk, ← div_eq_one, ← map_div, H2.mk_eq_one] at he
  obtain ⟨b, hb⟩ := he
  have eq (g h) :
      i ((R.cocycle _ R.sec_spec).val g h) =
        b g * ρ' (f g) (b h) / b (g * h) * ((R'.cocycle _ R'.sec_spec).val (f g) (f h)) :=
    congrArg (fun z : Z2 (ρ'.comp f) => z.val g h) ((eq_div_iff_mul_eq'.mp hb).symm)
  have hi' (g a) : i (ρ g a) = ρ' (f g) (i a) := hi g a
  choose F hF hF' using fun x : E =>
    honto.exists_ratio (R'.sec (f (p x))) (i (R.ψ (x / R.sec (p x))) * b (p x))
  simp only [sec_spec] at hF
  have ratio (x y z) (h : p z = p x * p y) :
      R'.ψ (F x * F y / F z) = i (R.ψ (x * y / z)) := by
    rw [R.cocycle_change _ R.sec_spec rfl rfl h,
      R'.cocycle_change _ R'.sec_spec (hF x) (hF y) (by rw [hF, h, map_mul]),
      map_mul i, eq, ← map_mul f, ← h, hF', hF', hF', map_div, map_mul, map_mul, hi']
    rw [mul_mul_mul_comm (i _) (b _) _ _, mul_div_mul_comm, mul_assoc]
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    simpa only [mul_div_cancel_right] using ratio x 1 1 (by rw [hx, one_mul])
  · intro x y
    rw [ratio _ _ _ (map_mul ..), div_self', one, map_one]

theorem exists_approx_of_cls {ρ' : Act G' A}
    (R : Relative p (ρ'.comp f)) (R' : Relative p' ρ')
    (honto : R'.Onto)
    (he : R.cls = H2.map ρ' (ρ'.comp f) f (.id _) (by intro _ _; rfl) R'.cls) :
    ∃ F, R.Approx R' f (.id _) F :=
  R.exists_approx R' f _ (by intro _ _; rfl) honto (by rw [H2.map_id, he])

variable {R R' f i} {F : E → E'}

theorem Approx.map_mul (h : R.Approx R' f i F) (h' : R'.Faithful) (x y) :
    F (x * y) = F x * F y :=
  (div_eq_one.mp (h' _ (by simp [h.proj]) (h.mul x y))).symm

theorem Approx.pow (h : R.Approx R' f i F) (x) (n : ℕ) :
    R'.ψ (F x ^ n / F (x ^ n)) = 1 := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, R'.div (map_one _) (by simp [h.proj]),
      one, h.psi _ (map_one _), one, map_one, div_self']
  | succ n ih =>
    rw [pow_succ, pow_succ, ← R'.ratio_trans (y := F (x ^ n) * F x)
      (by simp [h.proj]) (by simp [h.proj]), h.mul, mul_div_mul_right_eq_div, ih, mul_one]

theorem Approx.psi_pow (h : R.Approx R' f i F) (x) (n : ℕ) (hx : p (x ^ n) = 1) :
    R'.ψ (F x ^ n) = i (R.ψ (x ^ n)) := by
  have e := h.pow x n
  rw [R'.div (by rw [map_pow, h.proj, ← map_pow, ← map_pow, hx, map_one])
    (by rw [h.proj, hx, map_one]), h.psi _ hx] at e
  exact div_eq_one.mp e

theorem exists_hom_of_eq {p' : E' →* G}
    (R : Relative p ρ) (R' : Relative p' ρ)
    (honto : R'.Onto) (hfaith : R'.Faithful) (he : R.cls = R'.cls) :
    ∃ φ : E →* E', (∀ x, p' (φ x) = p x) ∧ (∀ x, p x = 1 → R'.ψ (φ x) = R.ψ x) := by
  obtain ⟨F, hF⟩ := exists_approx_of_cls (.id _) R R' honto
    (he.trans (H2.map_id ρ R'.cls).symm)
  have : F 1 = 1 :=
    mul_left_cancel ((hF.map_mul hfaith 1 1).symm.trans (by rw [one_mul, mul_one]))
  exact ⟨⟨⟨F, this⟩, hF.map_mul hfaith⟩, hF.proj, hF.psi⟩

/-- Conjugacy using H¹ vanishing on the image subgroup. -/
theorem exists_conjugator (R' : Relative p' ρ') (honto : R'.Onto)
    (p : E →* G) (f : G →* G') (hp : Function.Surjective p)
    (hv : VanH1 (ρ'.comp f))
    (l r : E →* E') (hl : ∀ x, p' (l x) = f (p x)) (hr : ∀ x, p' (r x) = f (p x))
    (he : ∀ x, p x = 1 → R'.ψ (l x) = R'.ψ (r x)) :
    ∃ y, p' y = 1 ∧ ∀ x, R'.ψ (y * l x / (r x * y)) = 1 := by
  let c x := R'.ψ (l x / r x)
  have mul (x y) : c (x * y) = c x * ρ' (f (p x)) (c y) := by
    unfold c
    rw [map_mul, map_mul, R'.ratio_mul (by rw [hl, hr]) (by rw [hl, hr]), hl]
  have one (x) (hx : p x = 1) : c x = 1 := by
    unfold c
    rw [R'.div (by rw [hl, hx, map_one]) (by rw [hr, hx, map_one]), he _ hx, div_self']
  choose s hs using fun g => hp g
  let b g := c (s g)
  have bc (x) : b (p x) = c x := by
    have hx : p (s (p x) / x) = 1 := by simp [hs]
    have h := mul (s (p x) / x) x
    rw [one _ hx, one_mul, hx, map_one, act_one, div_mul_cancel] at h
    exact h
  have hb : IsCrossed (ρ'.comp f) b := by
    intro g h
    obtain ⟨x, rfl⟩ := hp g
    obtain ⟨y, rfl⟩ := hp h
    rw [← map_mul, bc, bc, bc]
    exact mul x y
  obtain ⟨a, ha⟩ := hv b hb
  obtain ⟨y, hy, rfl⟩ := honto a
  refine ⟨y, hy, fun x => ?_⟩
  have h : R'.ψ (l x / r x) = ρ' (f (p x)) (R'.ψ y) / R'.ψ y :=
    (bc x).symm.trans (ha (p x))
  apply mul_right_cancel (b := R'.ψ (r x * y / r x))
  rw [R'.ratio_trans (by simp [hy, hl, hr]) (by simp [hy]),
    mul_div_assoc, R'.mul hy (by simp [hl, hr]), h,
    R'.conj _ hy, hr, one_mul, mul_comm, div_mul_cancel]

end OAI.NumberTheory.Langlands.Relative
