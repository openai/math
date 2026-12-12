module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Pattern
public import OAI.Analysis.UltrafilterScale

/-!
# Calibration patterns

At a fixed macro-index, we can use the sites of the pattern
to relate two normalizations:

* microscopic classical alphabets: StateSpace metrics
  (entropy-sized squared distances)
* ThermalSystem metrics on block posts (squared distance already divided by log k)
  and the matching macro scale.

For an alphabet family X:

* `p.block X` : prescribed rack using D's pattern, i.e.,
  stores fintype and decidable equality instances via D.
* `bandRack X` : same labels by definition; stores user instances.
* `p.readout` : trivial permutation from the former to the latter,
  to easily transfer despite possible instance mismatch.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Presentation Circuit
open scoped Topology

/-- Macro scale. -/
abbrev SelectedScales.scale {p : Plan} (f : SelectedScales p) : OAI.Analysis.Scale f.I where
  U := f.V
  weight i := (Real.log (p.K (f.n i)))⁻¹
  nonneg _ := (inv_pos.mpr (p.log_K_pos _)).le

/-- Bands written using concrete index instances downstream. -/
abbrev bandRack (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)] :
    Rack :=
  fun n => Reg.mkOf (fun b => Site b → X n)

private lemma Rack.dim_eq (X Y : Rack) {n b : ℕ} (e : X n b ≃ Y n b) :
    X.dim n b = Y.dim n b :=
  congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr e)

namespace Plan
variable (p : Plan)

/-- The replication pattern corresponding to the plan. -/
abbrev pattern (n : ℕ) : Pattern (p.sky n) where
  k := p.K n
  one_lt := p.one_lt_K n
  bits b := b
  law := tendsto_const_nhds.congr fun b => by
    change 2 / _ = p.t _ _ ^ 2 * _
    simpa only [sites, Nat.cast_pow, Nat.cast_ofNat] using (p.t_sq_sites n b).symm

variable (X : ℕ → Type) [∀ n, Alphabet (X n)]

/-- Using D instances. -/
abbrev block : Rack :=
  fun n => ((p.pattern n).block (X n)).toReg

lemma warm_block (n : ℕ) : ((p.block X).post p n).Warm :=
  (p.pattern n).warm_block _

lemma weight_block (n b : ℕ) :
    p.t n b ^ 2 * p.K n ^ 2 * Real.log ((p.block X).dim n b) =
      2 * (Real.log (p.K n))⁻¹ * width (X n) := by
  rw [show Real.log ((p.block X).dim n b) = ↑(sites b) * width (X n) by
    rw [sites, Nat.cast_pow, Nat.cast_ofNat]
    exact (p.pattern n).log_dim_block (X n) b]
  rw [← mul_assoc, mul_right_comm (_ ^ 2) (_ ^ 2), p.t_sq_sites]
  have hp := p.K_pos n
  have hl := p.log_K_pos n
  field_simp

lemma sized_block_of_bound
    (h : ∃ C, ∀ᶠ n in p.U, (Real.log (p.K n))⁻¹ * width (X n) ≤ C) :
    p.Sized (p.block X) := by
  obtain ⟨C, h⟩ := h
  refine ⟨2 * C, h.mono fun n hn => Eventually.of_forall fun b => ?_⟩
  dsimp only
  rw [weight_block, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn zero_le_two

lemma sized_block
    (h : ∃ C, ∀ᶠ n in p.U, width (X n) ≤ C * Real.log (p.K n)) :
    p.Sized (p.block X) := by
  obtain ⟨C, h⟩ := h
  refine p.sized_block_of_bound _ ⟨C, h.mono fun n hn => ?_⟩
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (p.log_K_pos n)).mpr hn

section
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]

abbrev readLabel (n b : ℕ) : p.block X n b ≃ bandRack X n b := Equiv.refl _

/-- Read a block on concrete labels. This permutation is the identity
on labels. -/
abbrev readout (n : ℕ) : (p.block X).post p n ⇝ (bandRack X).post p n :=
  MatrixIso.perm (p.readLabel X n)

lemma warm_bandRack (n : ℕ) : ((bandRack X).post p n).Warm :=
  (p.warm_block X n).equiv (p.readLabel X n)

lemma sized_bandRack_of_block (h : p.Sized (p.block X)) :
    p.Sized (bandRack X) :=
  h.fits.congr (Eventually.of_forall fun n => Eventually.of_forall fun b =>
    Rack.dim_eq (p.block X) (bandRack X) (p.readLabel X n b))

lemma sized_bandRack
    (h : ∃ C, ∀ᶠ n in p.U, width (X n) ≤ C * Real.log (p.K n)) :
    p.Sized (bandRack X) :=
  p.sized_bandRack_of_block _ (p.sized_block _ h)

end
end Plan

lemma SelectedScales.sized_block {p : Plan} (f : SelectedScales p)
    (X : ℕ → Type) [∀ n, Alphabet (X n)]
    (h : ∃ C, ∀ᶠ i in f.V, f.scale.weight i * width (X (f.n i)) ≤ C) :
    p.Sized (p.block X) :=
  p.sized_block_of_bound X (h.imp fun _ => f.eventually_iff.mp)

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
