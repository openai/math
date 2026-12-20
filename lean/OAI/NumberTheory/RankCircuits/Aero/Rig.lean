module

public import OAI.NumberTheory.RankCircuits.Aero.Hunt
public import OAI.NumberTheory.RankCircuits.Aero.Ticket
public import OAI.NumberTheory.RankCircuits.Aero.Decode

/-! # Block requests for inner sensor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S)


def drag (z : Sensor K α) (x y : ℝ) : ℝ :=
  z.size * (z.band.a*x + z.band.b*y)

abbrev block (z : Sensor K α) (n : ℕ) :
    Device S.Site ((Fin n → α) → L) where
  X := (Fin n → ℕ) × (Fin n → ℕ)
  loc := pair (S.core z.plus) (S.core z.minus)
  w x := -drag z (weight x.1/i.t) (weight x.2/i.t) - n * d.trim i z
  val x a := brick (d.signal z ∘ a) x.1 x.2
  isScore := by
    let p (j : Fin n → ℕ) := -drag z (weight j/i.t) 0 - n * d.trim i z
    let q (k : Fin n → ℕ) := -drag z 0 (weight k/i.t)
    convert (Layout.isScore_atom _ p).prod (Layout.isScore_atom _ q) using 1
    funext; dsimp [p,q,drag]; ring


lemma mint_block (z : Sensor K α) (n : ℕ) :
    mint (d.market i) (d.block i z n) = repeatBy (Fin n) (d.lens i z) := by
  rw [lens,openSensor,scope,←mint_bonus,repeatBy_mint]
  refine mint_eq (Equiv.arrowProdEquivProdArrow ..).symm
    (fun _ _ _ h j => ⟨fun e => congrFun (h.1 e) j,fun e => congrFun (h.2 e) j⟩) ?_ ?_

  · intro x; ext
    simp [block,brick,cell,Finset.prod_apply,add_comm (Polynomial.C _),
      Polynomial.coeff_X_add_C_pow,mul_comm]
  · intro x
    simp [block,weight,drag,scopeDev,front,rear,Finset.sum_add_distrib,← Finset.mul_sum]

    ring

variable {z : Sensor K α} (M : Mesh)

lemma drag_mono (hz : 0 ≤ z.size) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    drag z x y ≤ drag z x' y' := by
  have := z.band.pos
  have := z.band.pos'
  unfold drag
  gcongr

lemma packet_upper (hz : 0 ≤ z.size) (o : Pick n) :
    packet (d.market i) d.σ M i.t z o ≤
      repeatBy (Fin n) (d.lens i z) + coin (n * |d.trim i z - ideal i.t z|) := by
  have tn := d.tpos i
  cases o
  · rw [packet_none]
    refine add_nonneg (repeatBy_nn (d.lens_nn i hz)) ?_
    rw [← map_zero coin]
    exact coin_mono (by positivity)
  rename_i o
  rw [packet,wave,post,← mint_block,← mint_bonus,← mint_bonus]
  refine via (le_of (fun x => (x.1.val,x.2.val))
    (fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e),
      fun e => congrArg Subtype.val (h.2 e)⟩) (fun _ => rfl) ?_)
  intro x

  have hg := (M.step_pos z).le
  have h := drag_mono hz
    ((div_le_iff₀ tn).mpr (batch_le x.1 (mul_nonneg (cutP_nn hg _) tn.le)))
    ((div_le_iff₀ tn).mpr (batch_le x.2 (mul_nonneg (cutM_nn hg _) tn.le)))
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (d.trim i z - ideal i.t z)) (Nat.cast_nonneg (α:=ℝ) n)
  simp [debit_eq,drag,units,tick]
  unfold drag at h
  linear_combination h + ha


variable [Finite α] [Nonempty α]

private lemma overhead (n : ℕ) {x : Config S K α} (hx : x.Good) :
    ∃ fee : d.State S → ℝ, (∀ p : d.Rep S, Tendsto fee p.f (𝓝 0)) ∧
      ∀ i, ∀ u ∈ boxes (d.market i) d.σ M n i.t x,
        u ≤ repeatBy (Fin n) (d.raw i x) + coin (fee i) := by
  induction x using Config.induction_on
  case add h g =>
    obtain ⟨a,ha,fa⟩ := h (good_add.mp hx).1
    obtain ⟨b,hb,fb⟩ := g (good_add.mp hx).2
    refine ⟨fun i => a i + b i, fun p => by simpa using (ha p).add (hb p), fun i => ?_⟩
    rw [map_add,map_add,map_add,map_add]
    rintro _ ⟨_,hu,_,hv,rfl⟩
    exact (add_le_add (fa i _ hu) (fb i _ hv)).trans_eq (add_add_add_comm ..)

  case mask b f c s =>
    let z : Sensor K α := ⟨b,f,c,s⟩
    have hz : 0 ≤ z.size := good_mask.mp hx
    refine ⟨fun i => n * |d.trim i z - ideal i.t z|,
      fun p => by simpa using (d.trim_ideal p hz).abs.const_mul (n:ℝ), fun i => ?_⟩
    rw [raw_sensor,boxes_sensor]
    rintro _ ⟨o,rfl⟩
    exact d.packet_upper i M hz o
  all_goals exact ⟨fun _ => 0,fun _ => tendsto_const_nhds,by simp⟩


lemma block_spot (n : ℕ) {x : Config S K α} (hx : x.Valid) :
    cost (repeatBy (Fin n) (d.raw i x)) = ↑(n*d.spot x i) := by
  rw [cost_repeatBy, ← d.spot_coe hx, Fintype.card_fin,
    ← nsmul_eq_mul,EReal.coe_nsmul]


lemma ticket_upper [NumberField K] (m : Mean (d.Rep S)) (hn : 0 < n) {x : Config S K α}
    (hx : x.Valid) :
    ticket m d.σ M n x ≤ d.toll m x := by
  obtain ⟨fee,hf,h⟩ := d.overhead M n hx.good
  have hp : (0:ℝ) < n := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← add_zero ((n:ℝ)*d.toll ..)]
  refine ((peak_quote M hn d m hx).const_mul _).le (((d.quote_spot m hx).const_mul _).add
    (quote m hf)) fun i => ?_
  obtain ⟨u,hu,e⟩ := peak_witness (d.market i) d.σ M i.t hn hx.sep

  have a := cost_mono (h i _ hu)
  rwa [cost_coin,block_spot _ _ _ hx,e,← EReal.coe_add,EReal.coe_le_coe_iff] at a
