module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionSpin
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldString

/-!
# From exposed blocks within a state to mixing independent copies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

variable [ActionFacts] [FoldFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma independent {r : Lights ι} (hr : NaturalPrefixActions r)
    {x : StateSpace A t ι} (hx : ∀ n, x ∈ fixedSet r n) {n G} (h : G ∈ r n) :
    (x.power (StateBlocks n)).act G = x.power (StateBlocks n) := by
  let y := x.power (StateBlocks n)
  have t := tendsto_fold_power n x
  have nz := ray_nz hr h
  have t' : Tendsto (fun j => fold j n (y.act G)) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine (tendsto_iff_dist_tendsto_zero.mp t).congr (fun j => ?_)
    rw [← (isometry_spin j nz).dist_eq, fixed_spin hr hx j h, spin, spread_fold]
  have d : dist (y.act G) y / √2 ^ n = dist x x :=
    tendsto_nhds_unique tendsto_const_nhds ((t'.dist t).congr (fun j => dist_fold ..))
  rw [dist_self, div_eq_zero_iff] at d
  exact dist_eq_zero.mp (d.resolve_right (by positivity))

variable [TensorFacts] {R : Type} [RCLike R] {m : Mixer R ι} (v : m.Valid)
  (hr : NaturalPrefixActions m.lights) {x : StateSpace A t ι} (hx : ∀ n, x ∈ fixedSet m.lights n)
include v hr hx

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g : Matrix κ κ R}

lemma shuffled {n} (e : StateBlocks n ≃ κ) (h : star g * g = 1) :
    (x.power κ).act (m.mix g) = x.power κ := by
  apply (isometry_reindex (e.prodCongr (Equiv.refl ι)).symm).injective
  have t : (x.power κ).reindex (e.prodCongr (Equiv.refl ι)).symm = x.power _ :=
    pile_relabel e.symm (fun _ => x)
  rw [← act_reindex (m.good h), t]
  exact independent hr hx ⟨_, rotate_submatrix e h, (v.submatrix e g).symm⟩

open Matrix in
lemma padded (ν : Type) [Fintype ν] [DecidableEq ν]
    {n} (e : StateBlocks n ≃ κ ⊕ ν) (h : star g * g = 1) :
    (x.power κ).act (m.mix g) = x.power κ := by
  let b := fromBlocks g 0 0 (1 : Matrix ν ν R)
  have hb : star b * b = 1 := by
    rw [star_eq_conjTranspose] at h
    simp [b, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, h]
  have t : (x.power (κ ⊕ ν)).reindex (Equiv.sumProdDistrib ..) =
      (x.power κ).tensor (x.power ν) := pile_sum _
  have a := congrArg (StateSpace.reindex (Equiv.sumProdDistrib ..)) (shuffled v hr hx e hb)
  rw [← act_reindex (m.good hb), t, v.blocks, v.one,
      act_tensor (m.good h) (by simp), act_one] at a
  have d := sq_tensor ((x.power κ).act (m.mix g)) (x.power κ) (x.power ν) (x.power ν)
  simpa [a] using d.symm

lemma all_still : Still m x := by
  intro ν _ _ g hg
  let n := Fintype.card ν
  have hn : Fintype.card ν < 2^n := Nat.lt_two_pow_self
  refine padded v hr hx (Fin (2^n - Fintype.card ν))
    (n := n) (Fintype.equivOfCardEq ?_) hg
  rw [← Nat.card_eq_fintype_card, StateBlocks.card,
      Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hn.le]

end Rotor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
