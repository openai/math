module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice
import Mathlib.Combinatorics.Hall.Finite

/-!
# Rounding rotations by permutations

Hall's theorem, comparing volumes of unions of unit cubes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice

open Set MeasureTheory

variable {r n : ℕ} {L : ℝ}

abbrev Grid (L : ℝ) (r n : ℕ) := Box L r × Z n r

def encode (z : Disp r) (x : Z n r) : Disp r :=
  fun i => n * z i + (x i).val

def corner (y : Grid L r n) : Disp r :=
  encode y.1.z y.2

variable [NeZero n]

lemma reduce_encode (z : Disp r) (x : Z n r) : reduce n (encode z x) = x := by
  ext
  simp [reduce, encode]

lemma corner_inj : Function.Injective (corner : Grid L r n → _) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change encode a.z x = encode b.z y at h
  obtain rfl : x = y := by rw [← reduce_encode a.z x, h, reduce_encode]
  congr 1
  ext i
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (add_right_cancel (congrFun h i))

lemma exists_encode (z : Disp r) :
    ∃ (w : Disp r) (x : Z n r), encode w x = z := by
  refine ⟨fun i => z i / n, reduce n z, ?_⟩
  ext i
  simp only [encode, reduce, ZMod.val_intCast]
  rw [add_comm, Int.emod_add_mul_ediv]

lemma len_encode (z : Disp r) (x : Z n r) :
    |len (real (encode z x)) - n * len (real z)| ≤ r * (n : ℝ) := by
  have : (n : ℝ) * len (real z) = len ((n : ℝ) • real z) := by
    rw [len_smul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [this]
  apply (abs_norm_sub_norm_le ..).trans
  rw [← map_sub]
  refine len_le (Nat.cast_nonneg n) (fun i => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply, real, encode, smul_eq_mul]
  push_cast
  rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (x i).val_lt.le

lemma exists_corner [Tall L] (hr : Fits L r)
    {y : Grid L r n} (hy : y.1.Interior) {z : Disp r}
    (hz : len (real z) ≤ len (real (corner y)) + cost L 1) :
    ∃ y' : Grid L r n, corner y' = z := by
  obtain ⟨w,x,rfl⟩ := exists_encode (n := n) z
  refine ⟨(⟨w, ?_⟩, x), rfl⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hn' : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hr' : (r : ℝ) * n + r * n + cost L 1 ≤ cost L 12 * n := by
    calc
      _ ≤ (2 * r + cost L 1) * n := by
        linarith only [mul_le_mul_of_nonneg_left hn (cost_pos L 1).le]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add_left hr _).trans
        ((add_cost_le ..).trans (cost_le (by decide)))) hn'.le
  apply le_of_mul_le_mul_left _ hn'
  unfold corner at hz
  linarith only [hz, hr', (abs_le.mp (len_encode y.1.z y.2)).2,
    (abs_le.mp (len_encode w x)).1,
    mul_le_mul_of_nonneg_left (show _ ≤ _ - _ from hy) hn'.le]

/-- Hall argument from unit-cube volumes with an exceptional set of sources. -/
lemma perm_of_cover {A : Type*} [Fintype A] {f : A → Disp r}
    (h : Function.Injective f) (P : A → Prop) (R : A → A → Prop)
    {g : E r → E r} (hg : MeasurePreserving g)
    (cover : ∀ a, P a → ∀ x ∈ cube (f a), ∃ b, R a b ∧ g x ∈ cube (f b)) :
    ∃ e : Equiv.Perm A, ∀ a, P a → R a (e a) := by
  classical
  let t (a : A) := Finset.univ.filter (fun b => P a → R a b)
  have ht (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    by_cases hp : ∀ a ∈ s, P a
    · rw [← Nat.cast_le (α := ENNReal), ← volume_cubes _ h, ← volume_cubes _ h]
      apply le_trans _ (hg.measure_preimage _).le
      · apply measure_mono
        intro x hx
        obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
        obtain ⟨b,hb,hxb⟩ := cover a (hp a ha) x hxa
        have ht : b ∈ t a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hb⟩
        exact mem_iUnion₂.mpr ⟨b, Finset.mem_biUnion.mpr ⟨a,ha,ht⟩, hxb⟩
      · exact ((s.biUnion t).measurableSet_biUnion
          (fun _ _ => measurable_cube _)).nullMeasurableSet

    · push Not at hp
      obtain ⟨a,ha,hpa⟩ := hp
      exact Finset.card_le_card fun b _ =>
        Finset.mem_biUnion.mpr ⟨a,ha,by simp [t,hpa]⟩
  obtain ⟨e, he, het⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ht
  exact ⟨Equiv.ofBijective e ⟨he, Finite.surjective_of_injective he⟩,
    fun a => (Finset.mem_filter.mp (het a)).2⟩

def Rotates (U : Vec r → Vec r) (e : Equiv.Perm (Grid L r n)) : Prop :=
  ∀ y, y.1.Interior → len (real (corner (e y)) - U (real (corner y))) ≤ cost L 1

lemma exists_rot [Tall L] (hr : Fits L r) {U : Vec r → Vec r} (hu : Orthogonal U) :
    ∃ e : Equiv.Perm (Grid L r n), Rotates U e := by
  have h : MeasurePreserving hu.iso :=
    (LinearIsometryEquiv.ofSurjective hu.iso (LinearMap.surjective_of_injective
      (f := hu.iso.toLinearMap) hu.iso.injective)).measurePreserving
  refine perm_of_cover corner_inj (fun y : Grid L r n => y.1.Interior)
    (fun y y' => len (real (corner y') - U (real (corner y))) ≤ cost L 1) h ?_
  intro y hy x hx
  obtain ⟨z,hz⟩ := cube_cover (hu.iso x)
  have hd : dist (euclidean (real z)) (hu.iso (euclidean (real (corner y)))) ≤ cost L 1 := by
    apply (dist_triangle _ (hu.iso x) _).trans
    rw [dist_comm _ (hu.iso x), hu.iso.dist_map]
    exact (add_le_add (dist_cube hz) (dist_cube hx)).trans ((two_mul _).symm.trans_le hr)
  have hnorm := norm_le_norm_add hd
  rw [hu.iso.norm_map] at hnorm
  obtain ⟨y',rfl⟩ := exists_corner hr hy hnorm
  refine ⟨y', ?_, hz⟩
  rwa [hu.iso_euclidean, dist_eq_norm, ← map_sub] at hd

omit [NeZero n] in
/-- A fixed permutation, satisfying `Rotates` when possible. -/
def rot (L : ℝ) (U : Vec r → Vec r) : Equiv.Perm (Grid L r n) :=
  Classical.epsilon (Rotates U)

lemma rotates [Tall L] (hr : Fits L r) {U : Vec r → Vec r} (hu : Orthogonal U) :
    Rotates U (rot L (n := n) U) :=
  Classical.epsilon_spec (exists_rot hr hu)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice
