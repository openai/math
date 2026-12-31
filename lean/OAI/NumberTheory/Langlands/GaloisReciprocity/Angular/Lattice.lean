module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Quiet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Guard
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lattice balls: the outer boxes and the jitter set

Unit cubes, counting and edge probability via shrinking.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice

variable {r : ℕ} {L : ℝ}

abbrev E (r : ℕ) := EuclideanSpace ℝ (Fin r)

def cube (z : Disp r) : Set (E r) :=
  euclidean.symm ⁻¹' univ.pi (fun i => Ico (real z i) (real z i + 1))

lemma measurable_cube (z : Disp r) : MeasurableSet (cube z) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_ofLp (Fin r)).measurable

lemma volume_cube (z : Disp r) : volume (cube z) = 1 := by
  have h : MeasurePreserving (euclidean (r := r)).symm :=
    PiLp.volume_preserving_ofLp (Fin r)
  rw [cube, h.measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet, Real.volume_pi_Ico]
  simp

lemma mem_cube {z : Disp r} {x : E r} :
    x ∈ cube z ↔ (fun i => ⌊euclidean.symm x i⌋) = z := by
  rw [funext_iff]
  simp only [Int.floor_eq_iff, cube, mem_preimage, mem_univ_pi, real, mem_Ico]

lemma cube_cover (x : E r) : ∃ z, x ∈ cube z := ⟨_, mem_cube.mpr rfl⟩

lemma dist_cube {z : Disp r} {x : E r} (hx : x ∈ cube z) :
    dist x (euclidean (real z)) ≤ r := by
  have hi (i) : |(euclidean.symm x - real z) i| ≤ 1 := by
    obtain ⟨a,b⟩ := hx i (mem_univ i)
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith
  have := len_le zero_le_one hi
  rwa [mul_one, len, map_sub, LinearEquiv.apply_symm_apply, ← dist_eq_norm] at this

lemma volume_cubes {A : Type*} (s : Finset A) {f : A → Disp r} (hf : Function.Injective f) :
    volume (⋃ a ∈ s, cube (f a)) = s.card := by
  rw [measure_biUnion_finset _ (fun _ _ => measurable_cube _)]
  · simp [volume_cube]
  · intro a _ b _ hab
    exact disjoint_left.mpr (fun _ ha hb => hab (hf ((mem_cube.mp ha).symm.trans (mem_cube.mp hb))))

/-- The ball of lattice points of radius cost 40. -/
@[ext]
structure Box (L : ℝ) (r : ℕ) where
  z : Disp r
  ok : len (real z) ≤ cost L 40

namespace Box

lemma inj : Function.Injective (z : Box L r → _) :=
  fun _ _ h => Box.ext h

lemma coord (b : Box L r) (i) : |(b.z i : ℝ)| ≤ cost L 40 :=
  (abs_le_len _ _).trans b.ok

instance : Nonempty (Box L r) :=
  ⟨⟨0, by
    rw [show real (0 : Disp r) = 0 by ext; simp [real], len_zero]
    exact (cost_pos ..).le⟩⟩

lemma reduce_inj {n : ℕ} (hn : 2 * cost L 40 < n) :
    Function.Injective (fun b : Box L r => reduce n b.z) := by
  intro a b h
  ext i
  rw [← sub_eq_zero]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (n : ℤ))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun h i
  · rw [Int.natAbs_natCast]
    have hlt : (↑(a.z i - b.z i).natAbs : ℝ) < n := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      exact (abs_sub _ _).trans_lt ((add_le_add (a.coord i) (b.coord i)).trans_lt
        (by rwa [← two_mul]))
    exact_mod_cast hlt

instance : Finite (Box L r) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * cost L 40)
  have : NeZero n := ⟨(Nat.cast_pos.mp
    ((mul_pos (by norm_num) (cost_pos ..)).trans hn)).ne'⟩
  exact Finite.of_injective _ (reduce_inj hn)

instance : Fintype (Box L r) := Fintype.ofFinite _

/-- Safe margin inside the ball. -/
def Interior (b : Box L r) : Prop :=
  len (real b.z) ≤ cost L 40 - cost L 12

variable [Tall L]

lemma reduce_inj_cost {n : ℕ} (hn : cost L 42 ≤ n) :
    Function.Injective (fun b : Box L r => reduce n b.z) := by
  apply reduce_inj
  rw [two_mul]
  exact (add_cost_le ..).trans_lt ((cost_lt (by decide)).trans_le hn)

lemma card_bound : (Nat.card (Box L r) : ℝ) ≤ cost L 43 ^ r := by
  obtain ⟨n, hn, hn₁, hn₂⟩ := exists_mesh_size L 42 (by decide)
  have : NeZero n := ⟨hn.ne'⟩
  apply le_trans (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (reduce_inj_cost hn₁)))
  rw [Z, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn₂ _

end Box

open scoped Pointwise

/-- A convenient way to lower bound a proportion of lattice points is to show
that their unit cubes cover the full union shrunk by a factor c. -/
lemma usual_of_shrink {A : Type*} [Fintype A] {p : A → Prop} {f : A → Disp r}
    (hf : Function.Injective f) {c ε : ℝ} (hc : 0 ≤ c) (hp : 1 - ε ≤ c ^ r)
    (cover : ∀ a : A, ∀ x ∈ cube (f a), ∃ b, p b ∧ c • x ∈ cube (f b)) :
    Usual ε p := by
  classical
  let s := Finset.univ.filter p
  have hs : (s : Set A) = {a | p a} := by ext; simp [s]
  have hv : volume (c • ⋃ a ∈ Finset.univ, cube (f a)) ≤ volume (⋃ b ∈ s, cube (f b)) := by
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,-,ha⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb,hx'⟩ := cover a x ha
    exact mem_iUnion₂.mpr ⟨b, by simpa [s], hx'⟩
  rw [volume.addHaar_smul, volume_cubes _ hf, volume_cubes _ hf, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hv
  have hh : c ^ r * Nat.card A ≤ (s.card : ℝ) := by
    simpa [E, abs_of_nonneg (pow_nonneg hc _), ENNReal.toReal_ofReal (pow_nonneg hc _)] using
      ENNReal.toReal_mono (by simp) hv
  have hsum := congrArg (Nat.cast (R := ℝ)) (Set.ncard_add_ncard_compl (s : Set A))
  rw [Nat.cast_add, Set.ncard_coe_finset, hs] at hsum
  change ({a | p a}ᶜ.ncard : ℝ) ≤ ε * Nat.card A
  linarith only [hsum,hh,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (Nat.card A))]

lemma norm_le_norm_add {x y : E r} {d : ℝ} (h : dist x y ≤ d) :
    ‖x‖ ≤ ‖y‖ + d := by
  simpa only [dist_zero_right] using (dist_triangle x y 0).trans
    ((add_le_add_left h _).trans_eq (add_comm _ _))

/-- Dimension bound. -/
def Fits (L : ℝ) (r : ℕ) : Prop :=
  2 * (r : ℝ) ≤ cost L 1

lemma Fits.le (hr : Fits L r) : (r : ℝ) ≤ Real.exp L := by
  rw [← cost_one]
  exact le_trans (by linarith) hr

lemma usual_interior [Tall L] (hr : Fits L r) :
    Usual (cost L (-18)) (Box.Interior (r := r) (L := L)) := by
  have hc : 0 ≤ 1 - cost L (-19) :=
    sub_nonneg.mpr ((cost_le (by decide)).trans_eq (cost_zero L))
  have hp : 1 - cost L (-18) ≤ (1 - cost L (-19)) ^ r := by
    apply le_trans _ (one_add_mul_le_pow (by linarith) _)
    rw [mul_neg, ← sub_eq_add_neg]
    have : (r : ℝ) * cost L (-19) ≤ cost L (-18) := by
      rw [show (-18 : ℤ) = 1 + (-19) by decide, cost_add, cost_one]
      exact mul_le_mul_of_nonneg_right hr.le (cost_pos ..).le
    linarith
  apply usual_of_shrink Box.inj hc hp
  intro b x hx
  obtain ⟨z,hz⟩ := cube_cover ((1 - cost L (-19)) • x)
  have hb := (norm_le_norm_add (dist_cube hx)).trans (add_le_add_left b.ok _)

  have hi : len (real z) ≤ cost L 40 - cost L 12 := by
    apply (norm_le_norm_add ((dist_comm ..).trans_le (dist_cube hz))).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hb hc) _).trans
    rw [sub_mul, one_mul, mul_add, ← cost_add]
    have : cost L 1 + cost L 12 ≤ cost L (-19 + 40) :=
      (add_cost_le ..).trans (cost_le (by decide))
    unfold Fits at hr
    linarith only [hr,this,mul_nonneg (cost_pos L (-19)).le (Nat.cast_nonneg r)]
  exact ⟨⟨z, hi.trans (sub_le_self _ (cost_pos ..).le)⟩, hi, hz⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice
