module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Connection
public import OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHol
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal path transport along lines

Definitions, functoriality, and weight bounds. Connection formulas and
analytic comparison are proved separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open PowerSeries

variable {ι : Type} (p : Pole) (n : ℕ)
variable {K L : Type*} [Field K] [Field L]

/-- Formal arc. -/
def line (x a : K) : K⟦X⟧ := C x + C a * X

lemma constantCoeff_line (x a : K) : constantCoeff (line x a) = x := by simp [line]

lemma derivative_line (x a : K) : derivative (R := K) (line x a) = C a := by
  simp [line, Derivation.leibniz]

lemma map_line (φ : K →+* L) (x a : K) :
    map φ (line x a) = line (φ x) (φ a) := by simp [line]

def lines (z c : Coord ι → K) : Coord ι → K⟦X⟧ :=
  fun i => line (z i) (c i)

lemma constant_lines (z c : Coord ι → K) :
    constantCoeff ∘ lines z c = z :=
  funext fun _ => constantCoeff_line ..

lemma derivative_lines (z c : Coord ι → K) :
    (derivative (R := K)) ∘ lines z c = C ∘ c :=
  funext fun _ => derivative_line ..

variable [Algebra ℚ K] [Algebra ℚ L]

lemma clear_line (x a : K) (hx : Safe p x) : Clear p (line x a) := by
  intro b
  rw [isUnit_iff_constantCoeff, map_sub, constantCoeff_line,
    constantCoeff.map_rat_algebraMap]
  exact (clear_iff p _).mpr hx b

section
variable (x y a b : K)

/-- Formal holonomy for one moving endpoint. -/
def blade : Ones K⟦X⟧ n :=
  ⟨FormalHol.frame n (form p (line x a) (C a)), FormalHol.aug_frame ..⟩

lemma map_blade (φ : K →+* L) (hx : Safe p x) :
    mapOnes (map φ) (blade p n x a) = blade p n (φ x) (φ a) := by
  apply Subtype.ext
  change Series.map _ (FormalHol.frame ..) = FormalHol.frame ..
  rw [FormalHol.map_frame, map_form _ _ _ _ (clear_line _ _ _ hx), map_line, map_C]

lemma constant_blade :
    mapOnes constantCoeff (blade p n x a) = 1 := by
  apply Subtype.ext
  change Series.map _ (FormalHol.frame ..) = 1
  exact FormalHol.constantCoeff_frame ..

lemma blade_zero : blade p n x 0 = 1 := by
  have pr : FormalHol.prim (0 : K⟦X⟧) = 0 := by
    ext (_ | _)
    · simp [FormalHol.constantCoeff_prim]
    · simp [FormalHol.coeff_succ_prim]
  apply Subtype.ext
  change FormalHol.frame .. = 1
  ext l hl
  rw [FormalHol.frame_apply _ _ hl]
  cases l <;> simp [FormalHol.word, form, pr]

lemma blade_short (hn : 1 ≤ n) :
    (blade p n x a).val [false] =
      FormalHol.prim (C a * Ring.inverse (line x a)) := by
  change Series.get (FormalHol.frame _ _) _ = _
  rw [FormalHol.frame_cons _ _ _ hn, FormalHol.frame_nil]
  simp [form]

def drive1 : GL (W n) K⟦X⟧ := switch (blade p n x a, blade p n y b)

lemma map_drive1 (φ : K →+* L) (hx : Safe p x) (hy : Safe p y) :
    GeneralLinearGroup.map (map φ) (drive1 p n x y a b) =
      drive1 p n (φ x) (φ y) (φ a) (φ b) := by
  simp only [drive1, map_switch, map_blade _ _ _ _ _ hx, map_blade _ _ _ _ _ hy]

lemma constant_drive1 :
    GeneralLinearGroup.map (constantCoeff : K⟦X⟧ →+* K) (drive1 p n x y a b) = 1 := by
  simp only [drive1, map_switch, constant_blade, ← Prod.one_eq_mk, map_one]

lemma gradedScaling_drive1 :
    GradedScaling len 1 (drive1 p n x y a b).val := gradedScaling_switch _

lemma drive1_zero :
    drive1 p n x y 0 0 = 1 := by simp [drive1, blade_zero, ← Prod.one_eq_mk]

lemma drive1_short_empty (hn : 1 ≤ n) :
    (drive1 p n x y 0 b).val (short hn) emptyW =
      FormalHol.prim (C b * Ring.inverse (line y b)) := by
  rw [drive1, switch_val]
  simp only [blade_zero, inv_one, Submonoid.coe_one, rightMatrix_one, mul_one]
  rw [Series.leftMatrix_apply]
  simp [emptyW, short, blade_short _ _ _ _ hn]

end

section
variable {n}
variable {R : Type*} [CommRing R] {x : R}

lemma GradedScaling.empty_mulVec {M : Matrix (W n) (W n) R} (h : GradedScaling len x M) (v) :
    (M *ᵥ v) emptyW = v emptyW := by
  simp [mulVec, dotProduct, fun w => h emptyW w (by simp)]

lemma GradedScaling.short_row {M : Matrix (W n) (W n) R} (h : GradedScaling len x M) (hn : 1 ≤ n) (w) :
    M (short hn) w = (if w = emptyW then M (short hn) emptyW else 0) +
      (if short hn = w then x else 0) := by
  by_cases e : w = emptyW
  · simp [e, short_ne_empty]
  rw [ite_eq_right e, zero_add, h (short hn) w, len_short, pow_one]
  rw [len_short, Nat.one_le_iff_ne_zero]
  exact mt (len_eq_zero _).mp e

lemma GradedScaling.short_mulVec {M : Matrix (W n) (W n) R} (h : GradedScaling len x M) (hn : 1 ≤ n) (v) :
    (M *ᵥ v) (short hn) = M (short hn) emptyW * v emptyW + x * v (short hn) := by
  change ∑ j, M (short hn) j * v j = _
  conv => lhs; arg 2; ext; rw [h.short_row]
  simp [add_mul, Finset.sum_add_distrib]

lemma GradedScaling.inv_short {M : GL (W n) R} (h : GradedScaling len x M.val)
    (hn : 1 ≤ n) {y} (hy : x*y = 1) :
    (M⁻¹).val (short hn) emptyW = -(y * M.val (short hn) emptyW) := by
  have k := (h.inv hy).short_mulVec hn (M.val *ᵥ Pi.single emptyW 1)
  rw [mulVec_mulVec, M.inv_mul, one_mulVec, mulVec_single_one, Pi.single_eq_of_ne (short_ne_empty _)] at k
  apply eq_neg_of_add_eq_zero_left
  simpa [h.diag] using k.symm

end

variable [Fintype ι] [DecidableEq ι]
variable (z c : Coord ι → K)

/-- Formal transport in de Rham coordinates. -/
def drive : GL (Ix n ι) K⟦X⟧ :=
  tensorFamily (fun i => drive1 p n (z (i,false)) (z (i,true)) (c (i,false)) (c (i,true)))

lemma map_drive (φ : K →+* L) (hz : ∀ i, Safe p (z i)) :
    GeneralLinearGroup.map (map φ) (drive p n z c) = drive p n (φ ∘ z) (φ ∘ c) := by
  simp only [drive, map_tensorFamily, map_drive1 _ _ _ _ _ _ _ (hz _) (hz _), Function.comp_apply]

lemma constant_drive :
    GeneralLinearGroup.map (constantCoeff : K⟦X⟧ →+* K) (drive p n z c) = 1 := by
  simp only [drive, map_tensorFamily, constant_drive1]
  exact map_one tensorFamily

lemma gradedScaling_drive :
    GradedScaling deg 1 (drive p n z c).val :=
  GradedScaling.kron (fun _ => gradedScaling_drive1 _ _ _ _ _ _)

lemma drive_zero : drive p n z 0 = 1 := by
  simp only [drive, Pi.zero_apply, drive1_zero]
  exact map_one tensorFamily

/-- Scope of detection by straight arcs based at an arbitrary center.
The embedding `φ` determines the allowable slopes. The center can have arbitrary complex coordinates. -/
class ScalarRigidity : Prop where
  /-- If, for every slope, an endomorphism carries the top line of
  the moving flag no further in the flag than degree m, it is scalar. -/
  detect {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (φ : K →+* ℂ) (p : Pole) {m n : ℕ} (hn : m < n) (z : Coord ι → ℂ)
    (hz : ∀ i, Safe p (z i)) (T : Matrix (Ix n ι) (Ix n ι) ℂ⟦X⟧)
    (h : ∀ (c : Coord ι → K) w, m < deg w →
      ((drive p n z (φ ∘ c)).val * T * (drive p n z (φ ∘ c))⁻¹.val) w emptyIx = 0) :
    ∃ a : ℂ⟦X⟧, T = a • 1

  /-- Top lines at finitely many slopes span (generically). -/
  cyclic {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (φ : K →+* ℂ) (p : Pole) (n : ℕ) (z : Coord ι → ℂ)
    (hz : ∀ i, Safe p (z i)) :
    ∃ S : Finset (Coord ι → K), S.Nonempty ∧
      ∀ v : Ix n ι → ℂ⟦X⟧,
        (∀ c ∈ S, v ⬝ᵥ (drive p n z (φ ∘ c))⁻¹.val.col emptyIx = 0) → v = 0

/-! ## Corresponding analytic movement -/

namespace Site

variable {p} (t : Site p ι) (c : Coord ι → ℂ)

/-- Arc germ in lifted endpoints. -/
def ray (s : ℂ) := t.go (t.z + s • c)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma ray_zero : t.ray c 0 = t := by simp [ray]

open Filter Topology

omit [DecidableEq ι] in
lemma ray_near :
    ∀ᶠ s in 𝓝 (0 : ℂ),
      (t.ray c s).z = t.z + s • c ∧ ContinuousAt (t.ray c) s := by
  have hc : Continuous (fun s : ℂ => t.z + s • c) := by fun_prop
  filter_upwards [hc.continuousAt (x := 0) |>.eventually
    (show ∀ᶠ w in 𝓝 (t.z + (0:ℂ) • c), t.Sees w by simpa using t.eventually_sees)]
    with s hs
  exact ⟨z_go hs, (continuousAt_go hs).comp (f := fun s => (t, t.z + s • c)) (x := s)
    (continuousAt_const.prodMk hc.continuousAt)⟩

end Site

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
