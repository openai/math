module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.StackTensor
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Decodability
import all OAI.NumberTheory.ABC.Cost.StackBoundApply
import OAI.NumberTheory.ABC.Cost.StackBoundProof
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost.StackBound hiding transport transport_inv block copied inRange

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Benchmark interval condition for a stack over the ring of integers. -/
public structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)

private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((algebraMap (𝓞 K) K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  have inj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  exact (map_ne_zero_iff _ inj).mpr (d.det_ne i j)

private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp

private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  have value :
      benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P :=
    bench_eq d.skeleton
  rw [value] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d.skeleton) _) lo, up⟩

/-- Uniform bounds for stacks, as specialized to the master scale choices.
Nontrivial U has a full block from label 0; C has one by definition. -/
public theorem inRange_both (d : Data K σ) (H : ColdPrice K) (dec : d.Decodable) :
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i) := by
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply inRange d H (d.old j) i l
    rw [Data.old, ite_eq_left (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, ite_eq_left ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
