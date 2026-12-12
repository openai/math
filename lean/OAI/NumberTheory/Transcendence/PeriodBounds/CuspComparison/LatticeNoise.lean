module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SquaredMass

/-! # Diffusing with a cubical dither

Any frequency can be written as a difference of two bounded ones plus
a lattice vector plus an odd arbitrarily small error. This works
measure-preservingly: both bounded frequencies have the same distribution,
implemented on an additional list.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

def Lattice (z : ℂ) : Prop := (∃ i : ℤ, z.re = i) ∧ (∃ i : ℤ, z.im = i)

structure Air (R : Type) (d : ℝ) where
  noise : R → ℂ
  wind : ℂ → Equiv.Perm R
  error : ℂ → ℂ
  even : EvenList noise
  bound (r : R) : ‖noise r‖ ≤ 2
  symm : Function.Odd error
  small (z : ℂ) : ‖error z‖ ≤ d
  lattice (z : ℂ) (r : R) : Lattice ((z - error z) - (noise (wind z r) - noise r))

namespace Air

variable (N : ℕ)

private def target (x : ℝ) : ℤ := ⌊N * x / 2⌋ - ⌊N * -x / 2⌋

private def rem (x : ℝ) : ℝ := x - target N x / N

private lemma odd : Function.Odd (rem N) := by
  intro x; unfold rem target
  rw [neg_neg]; push_cast; ring

variable {N}

private abbrev Tile (N : ℕ) := ZMod N × ZMod N

private def sample (a : Tile N) : ℝ := ((a.1.val:ℝ) - a.2.val) / N

private def shift (x : ℝ) : Equiv.Perm (Tile N) :=
  Equiv.addRight (target N x, 0)

variable [NeZero N]

private lemma bounded (a : Tile N) : |sample a| ≤ 1 := by
  have : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [sample, abs_div, abs_of_pos this, div_le_one this, abs_le]
  have h (z : ZMod N) : (z.val:ℝ) ∈ Set.Icc (0:ℝ) N :=
    ⟨by positivity, by exact_mod_cast z.val_lt.le⟩
  constructor
  · linarith [(h a.1).1, (h a.2).2]
  · linarith [(h a.2).1, (h a.1).2]

private lemma tiny (x : ℝ) : |rem N x| ≤ 1 / N := by
  have : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [rem, le_div_iff₀ this, ← abs_of_pos this, ← abs_mul, abs_of_pos this, sub_mul,
    div_mul_cancel₀ _ this.ne', target, abs_le]
  push_cast
  constructor
  · linarith [Int.floor_le (N * x / 2), Int.lt_floor_add_one (N * -x / 2)]
  · linarith [Int.lt_floor_add_one (N * x / 2), Int.floor_le (N * -x / 2)]

private lemma residue (x : ℝ) (a : Tile N) :
    ∃ i : ℤ, (x - rem N x) - (sample (shift x a) - sample a) = i := by
  have hd : (N:ℤ) ∣ target N x -
      ((((shift x a).1.val:ℤ) - (shift x a).2.val) - (a.1.val - (a.2.val:ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [shift]
  obtain ⟨i,hi⟩ := hd
  use i
  rw [rem, sample, sample]
  have : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  field_simp
  have := congrArg (Int.cast : ℤ → ℝ) hi
  push_cast at this
  linarith

end Air
open Air

theorem air [Digit] {d : ℝ} (hd : 0 < d) :
    ∃ (R : Type), Alphabet R ∧ Nonempty (Air R d) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2/d)
    (show (1:ℝ) < Digit.val by exact_mod_cast Digit.prime.one_lt)
  let N := Digit.val^n
  have : NeZero N := ⟨pow_ne_zero _ Digit.prime.pos.ne'⟩
  refine ⟨Tile N × Tile N, inferInstance, ⟨{
    noise := fun a => ⟨sample a.1, sample a.2⟩
    wind := fun z => Equiv.prodCongr (Air.shift z.re) (Air.shift z.im)
    error := fun z => ⟨rem N z.re, rem N z.im⟩
    even := ⟨Equiv.prodCongr (Equiv.prodComm ..) (Equiv.prodComm ..), by
      intro a; apply Complex.ext <;> simp [sample] <;> ring⟩
    bound := fun _ => (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (bounded _) (bounded _)).trans (by norm_num))
    symm := fun z => Complex.ext (Air.odd N z.re) (Air.odd N z.im)
    small := fun _ => (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (Air.tiny _) (Air.tiny _)).trans ?_)
    lattice := fun z r => ⟨residue z.re r.1, residue z.im r.2⟩
  }⟩⟩
  rw [← add_div, div_le_iff₀ (by exact_mod_cast NeZero.pos N), mul_comm, ← div_le_iff₀ hd]
  simpa [N, one_add_one_eq_two] using hn.le

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
