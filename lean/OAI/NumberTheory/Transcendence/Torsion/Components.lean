module

public import OAI.NumberTheory.Transcendence.Torsion.QZ

/-!
# Local components of Q/Z

* `QZ.component p` acts by the coordinate idempotent.
* `QZ.frac p` maps `ℚ_[p]` to Q/Z with kernel `ℤ_[p]`.
* Compatibility with `mk`; scalar and matrix compatibility.
-/

@[expose] public section
noncomputable section
open scoped Matrix

namespace OAI.NumberTheory.Transcendence

namespace ZHat

/-- Coordinate idempotent. -/
def idemp (p : Nat.Primes) : ZHat := fun q => if q = p then 1 else 0

lemma idemp_apply (p q : Nat.Primes) : idemp p q = if q = p then 1 else 0 := rfl

@[simp] lemma idemp_apply_same (p : Nat.Primes) : idemp p p = 1 := by simp [idemp]

lemma idemp_mul (p q : Nat.Primes) :
    idemp p * idemp q = if p = q then idemp p else 0 := by
  funext r
  rcases eq_or_ne r p with (rfl | hr)
  · by_cases h : r = q <;> simp [idemp, h]
  · by_cases h : p = q
    · subst q; simp [idemp, hr]
    · simp [idemp, hr, h]

lemma dvd_idemp_mul_iff (x y : ZHat) (p : Nat.Primes) :
    x ∣ idemp p * y ↔ x p ∣ y p := by
  rw [dvd_iff]
  constructor
  · intro h; simpa using h p
  · intro h q
    rcases eq_or_ne q p with (rfl | hn)
    · simpa using h
    · simp [idemp, hn]

/-- Coordinate projection into the field. -/
def localMap (p : Nat.Primes) : ZHat →+* ℚ_[p.val] :=
  PadicInt.Coe.ringHom.comp (proj p)

lemma localMap_apply (p : Nat.Primes) (x : ZHat) : localMap p x = (x p : ℚ_[p.val]) := rfl

@[fun_prop]
lemma continuous_localMap (p : Nat.Primes) : Continuous (localMap p) :=
  continuous_subtype_val.comp (continuous_proj p)

end ZHat

namespace QZ
variable (p : Nat.Primes)

/-- Projection to the p-primary component. -/
def component : QZ →ₗ[ZHat] QZ := ZHat.idemp p • LinearMap.id

lemma component_apply (x : QZ) : component p x = ZHat.idemp p • x := rfl

lemma component_ofZMod_eq_zero (m : ℕ) [NeZero m] (z : ℤ) :
    component p (ofZMod m z) = 0 ↔ (m : ℤ_[p.val]) ∣ z := by
  rw [component_apply, smul_ofZMod, ofZMod_eq_zero, ← map_intCast (ZHat.mod m), ← map_mul,
    ZHat.mod_eq_zero, ZHat.dvd_idemp_mul_iff]
  simp

lemma component_component (q : Nat.Primes) (x : QZ) :
    component p (component q x) = if p = q then component p x else 0 := by
  rw [component_apply, component_apply, ← mul_smul, ZHat.idemp_mul]
  split
  · rfl
  · simp

lemma eq_zero_of_component {x : QZ} (h : ∀ p, component p x = 0) : x = 0 := by
  obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion x)
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨y, rfl⟩ := exists_ofZMod m hx
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
  rw [ofZMod_eq_zero, ← map_intCast (ZHat.mod m), ZHat.mod_eq_zero, ZHat.dvd_iff]
  intro q
  simpa using (component_ofZMod_eq_zero q m z).mp (h q)

lemma eq_of_component {x y : QZ} (h : ∀ p, component p x = component p y) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_component fun p => by rw [map_sub, h, sub_self]

set_option backward.isDefEq.respectTransparency false in
lemma component_mk_eq_zero (a : ℚ) :
    component p (mk a) = 0 ↔ ‖(a : ℚ_[p.val])‖ ≤ 1 := by
  have : NeZero a.den := ⟨a.pos.ne'⟩
  rw [← Rat.num_div_den a, ← ofZMod_intCast, component_ofZMod_eq_zero]
  push_cast
  constructor
  · rintro ⟨b, hb⟩
    have hb' : (a.num : ℚ_[p.val]) = (a.den : ℚ_[p.val]) * b := by
      simpa using congrArg PadicInt.Coe.ringHom hb
    rw [hb', mul_div_cancel_left₀ _ (NeZero.ne _)]
    exact b.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    simp
    erw [mul_div_cancel₀ _ (NeZero.ne _)]

lemma component_mk_congr {a b : ℚ} (h : ‖(a : ℚ_[p.val]) - b‖ ≤ 1) :
    component p (mk a) = component p (mk b) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, component_mk_eq_zero, Rat.cast_sub]
  exact h

def fracAux (x : ℚ_[p.val]) : QZ :=
  component p (mk (Padic.rat_dense p.val x zero_lt_one).choose)

lemma fracAux_spec {x : ℚ_[p.val]} {a : ℚ} (h : ‖x-a‖ ≤ 1) :
    fracAux p x = component p (mk a) := by
  apply component_mk_congr
  rw [show ∀ y : ℚ_[p.val], y - a = (y-x)+(x-a) by intro; abel]
  refine (Padic.nonarchimedean ..).trans (max_le ?_ h)
  rw [norm_sub_rev]
  exact (Padic.rat_dense p.val x zero_lt_one).choose_spec.le

/-- Local fractional part. -/
def frac : ℚ_[p.val] →+ QZ where
  toFun := fracAux p
  map_zero' := by rw [fracAux_spec p (a := 0) (by simp)]; simp
  map_add' := by
    intro x y
    obtain ⟨a, ha⟩ := Padic.rat_dense _ x zero_lt_one
    obtain ⟨b, hb⟩ := Padic.rat_dense _ y zero_lt_one
    rw [fracAux_spec p ha.le, fracAux_spec p hb.le, ← map_add, ← map_add]
    apply fracAux_spec
    rw [Rat.cast_add, add_sub_add_comm]
    exact (Padic.nonarchimedean ..).trans (max_le ha.le hb.le)

lemma frac_spec {x : ℚ_[p.val]} {a : ℚ} (h : ‖x-a‖ ≤ 1) :
    frac p x = component p (mk a) :=
  fracAux_spec p h

lemma frac_ratCast (a : ℚ) : frac p a = component p (mk a) :=
  frac_spec p (by simp)

lemma frac_eq_zero (x : ℚ_[p.val]) : frac p x = 0 ↔ ‖x‖ ≤ 1 := by
  constructor
  · obtain ⟨a, ha⟩ := Padic.rat_dense _ x zero_lt_one
    rw [frac_spec p ha.le, component_mk_eq_zero]
    intro h
    exact (sub_add_cancel x _ ▸ (Padic.nonarchimedean ..).trans (max_le ha.le h))
  · intro h
    rw [frac_spec p (a := 0) (by simpa using h)]
    simp

lemma frac_eq (x y : ℚ_[p.val]) : frac p x = frac p y ↔ ‖x-y‖ ≤ 1 := by
  rw [← sub_eq_zero, ← map_sub, frac_eq_zero]

lemma component_frac (q : Nat.Primes) (x : ℚ_[p.val]) :
    component q (frac p x) = if q = p then frac p x else 0 := by
  obtain ⟨a, ha⟩ := Padic.rat_dense _ x zero_lt_one
  rw [frac_spec p ha.le, component_component]
  split
  · subst q; rfl
  · rfl

lemma continuous_frac : Continuous (frac p) := by
  constructor
  intro s _
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1, zero_lt_one, ?_⟩
  intro y hy
  change frac p y ∈ s
  rwa [(frac_eq p y x).mpr (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le)]

lemma continuous_smul_fixed (x : QZ) : Continuous (fun a : ZHat => a • x) := by
  have : NeZero (addOrderOf x) := ⟨(torsion x).addOrderOf_pos.ne'⟩
  simp_rw [ZHat.smul_eq_nsmul _ (addOrderOf_nsmul_eq_zero x)]
  exact Continuous.comp (g := fun z : ZMod (addOrderOf x) => z.val • x)
    continuous_of_discreteTopology (ZHat.continuous_mod _)

instance : T2Space QZ := by
  have : IsClosed ((AddSubgroup.zmultiples (1:ℚ)) : Set ℚ) := by
    rw [show ((AddSubgroup.zmultiples (1:ℚ)) : Set ℚ) = Set.range (Int.cast : ℤ → ℚ) by
      ext; simp [AddSubgroup.mem_zmultiples_iff]]
    exact Int.isClosedEmbedding_coe_rat.isClosed_range
  infer_instance

lemma frac_mul (a : ZHat) (x : ℚ_[p.val]) :
    frac p (ZHat.localMap p a * x) = a • frac p x := by
  refine ZHat.denseRange_intCast.induction_on a
    (isClosed_eq ((continuous_frac p).comp ((ZHat.continuous_localMap p).mul continuous_const))
      (continuous_smul_fixed _)) ?_
  intro z
  rw [map_intCast, ← zsmul_eq_mul, map_zsmul, Int.cast_smul_eq_zsmul]

lemma frac_mv {m n : Type*} [Fintype n] (A : Matrix m n ZHat) (x : n → ℚ_[p.val]) :
    frac p ∘ (A.map (ZHat.localMap p) *ᵥ x) = mv A (frac p ∘ x) := by
  ext; simp [Matrix.mulVec, dotProduct, mv, frac_mul]

lemma component_eq_zero_of_coprime {m : ℕ} (h : p.val.Coprime m)
    {x : QZ} (hx : m • x = 0) : component p x = 0 := by
  have : NeZero m := by
    constructor
    rintro rfl
    simp [p.2.ne_one] at h
  obtain ⟨y, rfl⟩ := exists_ofZMod m hx
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
  have hu : IsUnit (m : ℤ_[p.val]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr h)
  exact (component_ofZMod_eq_zero p m z).mpr hu.dvd

lemma component_eq_of_prime_pow {k : ℕ}
    {x : QZ} (hx : (p.val ^ k) • x = 0) : component p x = x := by
  apply eq_of_component
  intro q
  rw [component_component]
  split_ifs with h
  · rfl
  · exact (component_eq_zero_of_coprime q (((Nat.coprime_primes q.2 p.2).mpr
      (fun e => h (Subtype.ext e))).pow_right k) hx).symm

lemma component_mv {m n : Type*} [Fintype n]
    (A : Matrix m n ZHat) (x : n → QZ) :
    component p ∘ mv A x = mv A (component p ∘ x) := by
  ext; simp [mv]

end QZ
end OAI.NumberTheory.Transcendence
