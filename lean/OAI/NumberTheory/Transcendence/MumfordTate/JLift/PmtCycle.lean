module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFModel
public import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-! # Cycles on a Frobenius annulus

Assemble consecutive copies of the annulus with overlap relation
`hi x_i = lo x_{i+1}` (and the degree twist placed on the wraparound edge).
Here are elementary properties of these sections, including identification
of degree-zero constants with the unramified field of the corresponding degree.
Used for potential monodromy, including the positive-degree H¹ lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Model

open Arith.Local Deep

variable {p : ℕ} [Fact p.Prime] (M : Model p)

abbrev C (h : ℕ) := ZMod h → M.A

def Homogeneous {h : ℕ} (d : ℤ) (x : M.C h) : Prop :=
  ∀ i, M.hi (x i) = (p : M.L) ^ (if i+1=0 then d else 0) * M.lo (x (i+1))

namespace Homogeneous

variable {M} {h : ℕ} {d d' : ℤ} {x y : M.C h}

lemma zero : M.Homogeneous d (0 : M.C h) := fun i => by simp

lemma one : M.Homogeneous 0 (1 : M.C h) := fun i => by simp

lemma zero_iff :
    M.Homogeneous 0 x ↔ ∀ i, M.hi (x i) = M.lo (x (i+1)) := by simp [Homogeneous]

lemma add (hx : M.Homogeneous d x) (hy : M.Homogeneous d y) :
    M.Homogeneous d (x+y) := fun i => by
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, mul_add, hx i, hy i]

lemma neg (hx : M.Homogeneous d x) : M.Homogeneous d (-x) := fun i => by
  rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, mul_neg, hx i]

lemma sub (hx : M.Homogeneous d x) (hy : M.Homogeneous d y) :
    M.Homogeneous d (x-y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma mul (hx : M.Homogeneous d x) (hy : M.Homogeneous d' y) :
    M.Homogeneous (d+d') (x*y) := fun i => by
  rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, hx i, hy i, mul_mul_mul_comm,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  split <;> simp

lemma smul (hx : M.Homogeneous d x) (r : ℚ_[p]) : M.Homogeneous d (r • x) := fun i => by
  rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, mul_smul_comm, hx i]

lemma act (hx : M.Homogeneous d x) (g : GQp p) : M.Homogeneous d (g • x) := fun i => by
  have hp (z : ℤ) : g • ((p : M.L) ^ z) = (p : M.L) ^ z := by
    change MulSemiringAction.toAlgHom ℚ_[p] M.L g _ = _
    rw [map_zpow₀, map_natCast]
  rw [Pi.smul_apply, Pi.smul_apply, hi_act, lo_act, hx i, smul_mul', hp]

lemma toBD_mem [NeZero h] (hx : M.Homogeneous d x) (i : ZMod h) :
    M.toBD (x i) ∈ BC p := by
  obtain ⟨y, hy, -⟩ := M.descend _ x hx
  rw [toBD_eq, ← hy]
  exact (y i).property

end Homogeneous

def tCycle (h : ℕ) : M.C h := fun i => (p : M.A) ^ i.val * M.t

variable {h : ℕ}

private lemma add_one [NeZero h] (i : ZMod h) :
    i.val+1 = (if i+1=0 then h else 0) + (i+1).val := by
  have hv := ZMod.val_lt i
  rcases Nat.eq_or_lt_of_le hv with he|he
  · change i.val+1=h at he
    have e : i+1=0 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod h) he
    simp [e, he]
  · change i.val+1<h at he
    have e := ZMod.val_natCast_of_lt he
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at e
    split
    · rename_i eq
      simp [eq] at e
    · rw [zero_add, e]

lemma tCycle_homogeneous (h : ℕ) [NeZero h] : M.Homogeneous h (M.tCycle h) := fun i => by
  simp only [tCycle, map_mul, map_pow, map_natCast, hi_t]
  rw [← mul_assoc, ← pow_succ, add_one, pow_add, mul_assoc]
  split <;> simp

lemma act_tCycle (h : ℕ) (g : GQp p) :
    g • M.tCycle h = (((cyc p g : ℤ_[p]) : ℚ_[p])) • M.tCycle h := by
  funext i
  have hp : g • (p : M.A) = (p : M.A) := map_natCast (MulSemiringAction.toAlgHom ℚ_[p] M.A g) _
  rw [Pi.smul_apply, Pi.smul_apply, tCycle, smul_mul', smul_pow', hp, act_t,
    mul_smul_comm]

variable (p) in
def arithmetic : GQp p := (exists_geoFrob p).choose⁻¹

variable (p) in
lemma arithmetic_spec : IsGeoFrob (arithmetic p)⁻¹ p := by
  rw [arithmetic, inv_inv]; exact (exists_geoFrob p).choose_spec

lemma hi_scalar_arithmetic (x) : M.hi (M.scalar x) = M.lo (M.scalar (arithmetic p • x)) := by
  rw [M.hi_scalar (arithmetic_spec p), inv_inv]

variable (p) in
def galUnram (g : GQp p) : unram p →ₐ[ℚ_[p]] unram p :=
  MulSemiringAction.toAlgHom _ _ g

variable (p) in
def coeffField (h : ℕ) : IntermediateField ℚ_[p] (unram p) where
  toSubalgebra := (galUnram p (arithmetic p ^ h)).equalizer (AlgHom.id _ _)
  inv_mem' := by
    intro x hx
    change _ = x⁻¹
    change galUnram p _ x = x at hx
    rw [map_inv₀, hx]

/-- Coefficient field; wrapped to isolate elaboration costs. -/
def E (_M : Model p) (h : ℕ) : Type := coeffField p h

instance (h : ℕ) : NontriviallyNormedField (M.E h) :=
  inferInstanceAs (NontriviallyNormedField (coeffField p h))

instance (h : ℕ) : NormedAlgebra ℚ_[p] (M.E h) :=
  inferInstanceAs (NormedAlgebra ℚ_[p] (coeffField p h))

def emb (i : ZMod h) : M.E h →ₐ[ℚ_[p]] unram p :=
  (galUnram p (arithmetic p ^ i.val)).comp (coeffField p h).val

lemma emb_zero (x : M.E h) : M.emb 0 x = x.1 := by
  change (arithmetic p ^ _) • x.1 = x.1
  rw [ZMod.val_zero, pow_zero, one_smul]

lemma emb_zero_fixed (x : M.E h) :
    (arithmetic p ^ h) • M.emb 0 x = M.emb 0 x := by
  rw [emb_zero]
  exact x.2

lemma emb_apply (i : ZMod h) (x : M.E h) :
    M.emb i x = (arithmetic p ^ i.val) • M.emb 0 x := by
  rw [emb_zero]
  rfl

lemma emb_range_zero (u : unram p) (hu : (arithmetic p ^ h) • u = u) :
    ∃ x : M.E h, M.emb 0 x = u := by
  refine ⟨⟨u, hu⟩, ?_⟩
  change (arithmetic p ^ _) • u = u
  rw [ZMod.val_zero, pow_zero, one_smul]

lemma norm_emb (i : ZMod h) (x : M.E h) : ‖M.emb i x‖ = ‖x‖ := by
  exact norm_gqp_apply (arithmetic p ^ i.val) x.1.1

lemma isometry_emb (i : ZMod h) : Isometry (M.emb i) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_emb, dist_eq_norm]

/-- Inclusion as degree zero sections. -/
def incl (h : ℕ) : M.E h →ₐ[ℚ_[p]] M.C h :=
  AlgHom.pi (fun i => M.scalar.comp (M.emb i))

lemma incl_apply (x) (i : ZMod h) : M.incl h x i = M.scalar (M.emb i x) := rfl

variable [NeZero h]

lemma emb_add_one (i : ZMod h) (x : M.E h) :
    M.emb (i+1) x = arithmetic p • M.emb i x := by
  rw [emb_apply, M.emb_apply i, ← mul_smul, ← pow_succ', add_one, Nat.add_comm,
    pow_add, mul_smul]
  split
  · rw [emb_zero_fixed]
  · rw [pow_zero, one_smul]

lemma incl_homogeneous (x : M.E h) : M.Homogeneous 0 (M.incl h x) :=
  Homogeneous.zero_iff.mpr fun i => by
    rw [incl_apply, incl_apply, hi_scalar_arithmetic, emb_add_one]

lemma norm_incl (x : M.E h) : ‖M.incl h x‖ = ‖x‖ := by
  have e (i : ZMod h) : ‖M.incl h x i‖ = ‖x‖ := by rw [incl_apply, norm_scalar, norm_emb]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (e i).le
  · rw [← e 0]
    exact norm_le_pi_norm _ _

lemma isometry_incl : Isometry (M.incl h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_incl, dist_eq_norm]

lemma incl_range (x : M.C h) (hx : M.Homogeneous 0 x) : ∃ y, M.incl h y = x := by
  obtain ⟨u, hu⟩ := M.constant x (Homogeneous.zero_iff.mp hx) 0
  have he (n : ℕ) : x n = M.scalar ((arithmetic p ^ n) • u) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      apply M.lo_injective
      rw [Nat.cast_succ, ← Homogeneous.zero_iff.mp hx, ih, hi_scalar_arithmetic,
        pow_succ', mul_smul]
  have huv : (arithmetic p ^ h) • u = u := by
    apply M.scalar_isometry.injective
    rw [←he, ZMod.natCast_self, hu]

  obtain ⟨y, rfl⟩ := M.emb_range_zero _ huv
  refine ⟨y, funext fun i => ?_⟩
  rw [incl_apply, emb_apply, ← he, ZMod.natCast_zmod_val]

end OAI.NumberTheory.Transcendence.FF.Model
