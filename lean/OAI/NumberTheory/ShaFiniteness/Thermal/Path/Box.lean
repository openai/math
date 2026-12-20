module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Basic

/-!
## Track cap and discretization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open MeasureTheory Filter

abbrev strip (p : Param) := Set.Icc (-(2*M p)) (2*M p)

lemma outside {p : Param} {z} (h : z ∉ strip p) :
    z < -(2*M p) ∨ 2*M p < z := by
  simpa only [strip, Set.mem_Icc, not_and_or, not_le] using h

lemma strip_const (p : Param) (c : ℝ) :
    (∫ _ in strip p, c) = 4 * M p * c := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [M_pos p]), smul_eq_mul]
  ring

variable {L : Type*} [Lattice L] [BoundedOrder L]

structure Boxed (p : Param) (X : Track L) : Prop where
  lo {z} : z < -(2*M p) → X z = ⊤
  hi {z} : 2*M p < z → X z = ⊥

lemma Boxed.agree {p : Param} {X Y : Track L} (x : Boxed p X) (y : Boxed p Y)
    {z} (h : z ∉ strip p) : X z = Y z := by
  rcases outside h with l|u
  · rw [x.lo l, y.lo l]
  · rw [x.hi u, y.hi u]

variable (p : Param)

def snap (z : ℝ) := ⌊z / δ p⌋

lemma snap_mono : Monotone (snap p) :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h (δ_pos p).le)

lemma snap_err (z) : |z - snap p z * δ p| ≤ δ p := by
  unfold snap
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (δ_pos p)).mp (Int.floor_le _)))]
  linear_combination ((div_lt_iff₀ (δ_pos p)).mp (Int.lt_floor_add_one (z / δ p))).le

variable {f : ℝ → L}

def train (hf : Antitone f) : Track L where
  atZ z := if z < -(2*M p) then ⊤ else if 2*M p < z then ⊥ else f (snap p z * δ p)
  anti _ _ h := by
    dsimp
    split_ifs <;> try order
    exact hf (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (snap_mono p h)) (δ_pos p).le)
  finite := by
    let g := fun i : ℤ => f (i * δ p)
    let s := Set.finite_Icc (snap p (-(2*M p))) (snap p (2*M p))
    apply (((s.image g).insert ⊥).insert ⊤).subset
    rintro _ ⟨z,rfl⟩
    dsimp
    split_ifs with lo hi
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,⟨snap_mono p (not_lt.mp lo),snap_mono p (not_lt.mp hi)⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ h => ite_eq_left h
  high := by
    filter_upwards [eventually_gt_atTop (2*M p)] with z hz
    rw [ite_eq_right (by linarith [M_pos p]), ite_eq_left hz]

lemma train_box (hf : Antitone f) : Boxed p (train p hf) where
  lo h := ite_eq_left h
  hi h := (ite_eq_right (by linarith [M_pos p])).trans (ite_eq_left h)

lemma train_in (hf : Antitone f) {z} (hz : z ∈ strip p) :
    train p hf z = f (snap p z * δ p) :=
  (ite_eq_right (not_lt.mpr hz.1)).trans (ite_eq_right (not_lt.mpr hz.2))

end OAI.NumberTheory.ShaFiniteness.Thermal
