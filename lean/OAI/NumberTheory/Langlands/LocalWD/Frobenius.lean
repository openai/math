module

public import OAI.NumberTheory.Langlands.WD.Root
public import OAI.NumberTheory.Langlands.LocalWD.Comparison

/-!
# Comparison with Frobenius

Axiomatize the properties of the semistable period ring needed to set up
WD frames (around a given smooth frame with no WD action yet).

Think `k` an algebraic closure of the p-adics, `S` semistable periods with
coefficients `k`, `L` de Rham period field. `K` the local field.
The smooth subring of `S` is assumed to identify with locally constant
functions on Z-hat with values in `k`, via a specialization to `L` composed
with the powers of Frobenius.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD

open Filter Topology LocalWeil WeilDegree

set_option autoImplicit false

variable {k K S L : Type} [Field k]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [CommRing S] [Algebra k S] [Field L] [Algebra k L]


def weight (w : LocalWeil K) : ℤ := deg w * absResDegree K

def twisted (t : AbsGal K →* S ≃ₐ[k] S) (φ : S ≃ₐ[k] S) (w : LocalWeil K) :=
  t (toGalois K w) * φ ^ (- weight w)

def Smooth (t : AbsGal K →* S ≃ₐ[k] S) (x : S) : Prop :=
  ∀ᶠ g in 𝓝 1, t g x = x

variable (k K S L) in
structure PhiRing where
  t : AbsGal K →* S ≃ₐ[k] S
  φ : S ≃ₐ[k] S
  d : Derivation k S S
  eps : S →ₐ[k] L
  commute (g) : Commute φ (t g)
  d_phi (x) : d (φ x) = ((resChar K).val : k) • φ (d x)
  d_t (g x) : d (t g x) = t g (d x)
  rigid (x) : Smooth t x →
    d x = 0 ∧ (∀ w, twisted t φ w x = x) ∧ ∃ y, algebraMap k L y = eps x
  ext {x y} : Smooth t x → Smooth t y →
    (∀ n : ℕ, eps ((φ ^ n) x) = eps ((φ ^ n) y)) → x = y
  onto (f : ℕ → k) {m : ℕ} : 0 < m → Function.Periodic f m →
    ∃ x, Smooth t x ∧ ∀ n : ℕ, eps ((φ ^ n) x) = algebraMap k L (f n)

namespace PhiRing

variable (C : PhiRing k K S L)

abbrev s := twisted C.t C.φ

def comparison : Comparison k (AbsGal K) (LocalWeil K) S where
  J := AbsGal K
  small := 𝓝 1
  τ := id
  t g := (C.t g).toAlgHom
  π := toGalois K
  s w := (C.s w).toAlgHom
  d := C.d
  L := L
  eps := C.eps
  rigidity := C.rigid

theorem s_one : C.s 1 = 1 := by simp [s, twisted, weight]

theorem s_mul (w v) : C.s (w * v) = C.s w * C.s v := by
  simp only [s, twisted, weight, deg_mul, add_mul, neg_add, map_mul, zpow_add]
  rw [← mul_assoc, mul_assoc _ (C.t _), ← ((C.commute _).zpow_left _).eq]
  simp only [mul_assoc]

theorem commute_s (w) : Commute C.φ (C.s w) :=
  (C.commute _).mul_right ((Commute.refl _).zpow_right _)

theorem s_phi (w) : C.φ ^ weight w * C.s w = C.t (toGalois K w) := by
  rw [s, twisted, ← mul_assoc, ((C.commute _).zpow_left _).eq,
    mul_assoc, zpow_neg, mul_inv_cancel, mul_one]

section
variable [CharZero k]

theorem d_phi_zpow (n : ℤ) (x) :
    C.d ((C.φ ^ n) x) = ((resChar K).val : k) ^ n • (C.φ ^ n) (C.d x) := by
  have hp : ((resChar K).val : k) ≠ 0 := Nat.cast_ne_zero.mpr (resChar K).prop.ne_zero
  induction n using Int.induction_on with
  | zero => simp
  | succ n h =>
    rw [add_comm, zpow_add, zpow_one, AlgEquiv.mul_apply, d_phi, h,
      zpow_add₀ hp, zpow_one, mul_smul, AlgEquiv.mul_apply, map_smul]
  | pred n h =>
    apply C.φ.injective
    apply smul_right_injective _ hp
    beta_reduce
    rw [← C.d_phi, map_smul, smul_smul, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    rw [show (C.φ * C.φ ^ (-↑n - 1 : ℤ)) = C.φ ^ (-↑n : ℤ) from
          by simpa using (zpow_add C.φ 1 (-↑n - 1 : ℤ)).symm,
      show ((resChar K).val : k) * _ = _ from ?_]
    · exact h
    · simpa using (zpow_add₀ hp (1 : ℤ) (-↑n - 1 : ℤ)).symm

theorem d_s (w x) :
    C.s w (C.d x) = (q (LocalWeil K) : k) ^ deg w • C.d (C.s w x) := by
  unfold s twisted
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, d_t, d_phi_zpow, map_smul, smul_smul]
  have h : q (LocalWeil K) = (resChar K).val ^ absResDegree K :=
    resCard_eq_resChar_pow K
  rw [zpow_neg ((resChar K).val : k), weight, mul_comm (deg w), zpow_mul, zpow_natCast,
    ← Nat.cast_pow, ← h,
    mul_inv_cancel₀ (zpow_ne_zero _ (cast_q_ne_zero _)), one_smul]

end

variable {m n v : Type}

def Sm (Y : Matrix m n S) : Prop := ∀ᶠ g in 𝓝 1, Y.map (C.t g) = Y

theorem sm_iff [Finite m] [Finite n] (Y : Matrix m n S) :
    C.Sm Y ↔ ∀ i j, Smooth C.t (Y i j) := by
  unfold Sm Smooth
  simp only [← eventually_all]
  exact eventually_congr (.of_forall fun _ => Matrix.ext_iff.symm)

theorem sm_one [DecidableEq m] : C.Sm (1 : Matrix m m S) :=
  Eventually.of_forall fun _ => map_one_mat _

theorem sm_const (X : Matrix m n k) : C.Sm (X.map (algebraMap k S)) :=
  Eventually.of_forall fun _ => Matrix.ext fun _ _ => (C.t _).commutes _

theorem sm_mul [Fintype n] {X : Matrix m n S} {Y : Matrix n v S}
    (hx : C.Sm X) (hy : C.Sm Y) : C.Sm (X * Y) := by
  filter_upwards [hx, hy] with g h h'
  rw [Matrix.map_mul, h, h']

theorem map_map (X : Matrix m n S) (f g : S ≃ₐ[k] S) :
    (X.map f).map g = X.map (g * f) :=
  Matrix.ext fun _ _ => (AlgEquiv.mul_apply ..).symm

theorem sm_phi {X : Matrix m n S} (hx : C.Sm X) : C.Sm (X.map C.φ) := by
  filter_upwards [hx] with g h
  rw [map_map, ← (C.commute _).eq, ← map_map, h]

variable {X Y : Matrix m n S}

theorem sm_ext (hx : C.Sm X) (hy : C.Sm Y)
    (h : ∀ i : ℕ, (X.map (C.φ ^ i)).map C.eps = (Y.map (C.φ ^ i)).map C.eps) : X = Y :=
  Matrix.ext fun i j => C.ext
    (hx.mono fun _ e => Matrix.ext_iff.mpr e i j)
    (hy.mono fun _ e => Matrix.ext_iff.mpr e i j)
    fun n => Matrix.ext_iff.mpr (h n) i j

theorem sm_rigid (hx : C.Sm X) :
    X.map C.d = 0 ∧ (∀ w, X.map (C.s w) = X) ∧
      ∀ i j, ∃ a, algebraMap k L a = C.eps (X i j) := by
  have h i j := C.rigid (X i j) (hx.mono fun _ e => Matrix.ext_iff.mpr e i j)
  exact ⟨Matrix.ext fun i j => (h i j).1, fun w => Matrix.ext fun i j => (h i j).2.1 w,
    fun i j => (h i j).2.2⟩

theorem sm_lift [Finite m] [Finite n]
    (Z : ℕ → Matrix m n S) (hz : ∀ i, C.Sm (Z i))
    {a : ℕ} (ha : 0 < a) (hp : ∀ i, (Z (i+a)).map C.eps = (Z i).map C.eps) :
    ∃ Y, C.Sm Y ∧ ∀ i : ℕ, (Y.map (C.φ ^ i)).map C.eps = (Z i).map C.eps := by
  choose z e using fun j k i => (C.sm_rigid (hz i)).2.2 j k
  have h j k : Function.Periodic (z j k) a := fun i =>
    (algebraMap _ L).injective (by rw [e, e]; exact Matrix.ext_iff.mpr (hp i) j k)
  choose y hy hy' using fun j k => C.onto (z j k) ha (h j k)
  exact ⟨Matrix.of y, (C.sm_iff _).mpr hy,
    fun i => Matrix.ext fun j k => (hy' j k i).trans (e j k i)⟩

variable [Fintype m] [DecidableEq m]

section

variable {R : Type} [CommRing R] {M : Matrix m m R} {R' : Type} [CommRing R']
  {F : Type} [FunLike F R R'] [RingHomClass F R R']

theorem mul_inv (h : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem inv_mul (h : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem map_inv (h : IsUnit M) (f : F) : M⁻¹.map f = (M.map f)⁻¹ := by
  symm; apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, mul_inv h, map_one_mat]

theorem unit_inv (h : IsUnit M) : IsUnit M⁻¹ :=
  ⟨⟨_, M, inv_mul h, mul_inv h⟩, rfl⟩

theorem unit_map (h : IsUnit M) (f : F) : IsUnit (M.map f) :=
  h.map (RingHom.mapMatrix (m := m) (f : R →+* R'))

end

theorem sm_inv {M : Matrix m m S} (h : IsUnit M) (hs : C.Sm M) : C.Sm M⁻¹ := by
  filter_upwards [hs] with g hg
  rw [map_inv h, hg]

theorem unit_lift
    (Z : ℕ → Matrix m m S) (hz : ∀ i, C.Sm (Z i)) (hu : ∀ i, IsUnit (Z i))
    {a : ℕ} (ha : 0 < a) (hp : ∀ i, (Z (i+a)).map C.eps = (Z i).map C.eps) :
    ∃ Y, IsUnit Y ∧ C.Sm Y ∧ ∀ i : ℕ, (Y.map (C.φ ^ i)).map C.eps = (Z i).map C.eps := by
  obtain ⟨Y, h, e⟩ := C.sm_lift Z hz ha hp
  obtain ⟨Y', h', e'⟩ := C.sm_lift (fun i => (Z i)⁻¹)
    (fun i => C.sm_inv (hu i) (hz i)) ha
    (fun i => by rw [map_inv (hu _), map_inv (hu _), hp])
  have he : Y * Y' = 1 := C.sm_ext (C.sm_mul h h') C.sm_one fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, e, e', ← Matrix.map_mul, mul_inv (hu i), map_one_mat (C.φ ^ i)]
  exact ⟨Y, ⟨⟨_, _, he, mul_eq_one_comm.mpr he⟩, rfl⟩, h, e⟩

end PhiRing
end OAI.NumberTheory.Langlands.LocalWD
