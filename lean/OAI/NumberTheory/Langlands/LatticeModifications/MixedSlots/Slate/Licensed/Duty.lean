module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Currency

/-!
# Paying for the tail by sampler lag

With a dispatch-sale criterion and an arbitrarily small shave, choose a sampler
charging just for the selected components. Use its sharp tail control at the
shaved sticker. Then as usual: remove shave (finite tails) and slack,
translate from base bid to actual purse; shift for offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Campaign Trial AG _root_.Topology
open Sampling
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {a : Trial w} {O : Layer (w.shape w.base)} {M : Farm O}

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

namespace Slate.Licensed

variable [HaveLandings] [HaveLocale]

variable {τ : Antenna a} {B : OrderSheet a.U a.Pose A}
  {m : Slate a M} (h : m.Licensed) (r : Trading τ B)
include h r

lemma cost_tail (d e) (ask : m.Claim d e) :
    TailLE (m.cost B d) (m.cost B e) (w.factor w.base * m.rules.charge d e (m.L - M.cl d)) := by
  obtain ⟨L⟩ := r.ramp
  have rich := h.rich r
  have base := Registry.strikes_bid rich (h.proper.cap e)
  have cap := h.proper.cap d
  refine tail_of_lower (Registry.bid_finite_tail rich cap) fun u hu => ?_
  rw [Registry.lower_bid rich cap hu.le]
  have fit : Fit (s := w.base) (shave (m.rules.post d) u) := by
    rw [h.proper.shave_post]
    exact h.fit _
  intro t ht
  let J := m.L - M.cl d
  have tends : Tendsto (fun ε => t * (w.factor w.base * (m.rules.charge d e J + ε)))
      (𝓝[>] 0) (𝓝 (t * (w.factor w.base * m.rules.charge d e J))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        ((tendsto_id (x := 𝓝 0)).const_add (m.rules.charge d e J))))
  refine ge_of_tendsto tends ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨T, sale, flash⟩ := ask h.pass u ε hu he
  have g := (r.hot.toll L ⟨fit, h.fit e, one_pos, sale.ball, flash⟩).tail
    (r.stock.bank L T) (sale.sells _ rfl rfl (fun _ => And.left) (fun c =>
      w.globe.tame.canvas T c (fun _ _ _ => Set.univ) (fun _ _ _ => Filter.univ_mem)
        (fun _ => ∅) (by simp))) fit.capped zero_le_one base rich
  rw [one_pow, mul_one] at g
  exact g _ ht

lemma tail (d e) (u : ℝ)
    (ask : m.Claim (d + m.rules.flat (-u)) e) :
    TailLE (a.purse B (fun x => m.fee d x - u)) (a.purse B (m.fee e))
      (m.bill d e u) := by
  let d' := d + m.rules.flat (-u)
  have crit i : (m.rules.crop.row i).eval e < (m.rules.crop.row i).eval d' ↔
      u < m.rules.depth * (m.rules.crop.row i).eval (d-e) := by
    rw [show d' = d + m.rules.flat (-u) from rfl,
      map_add, Statute.flat, map_smul, Parameter.Touch.eval_scalar,
      smul_eq_mul, mul_one, neg_div, ← sub_eq_add_neg, lt_sub_comm,
      div_lt_iff₀' h.proper.depth_pos, map_sub]
  have cl : M.cl d' = M.cl d := by rw [map_add, Statute.flat_cl, add_zero]
  unfold Trial.purse
  rw [← h.fee_shave, (h.cost_forms r d').env, (h.cost_forms r e).env]
  have price : w.factor w.base * m.rules.charge d' e (m.L - M.cl d') =
      m.bill d e u := by
    rw [cl, Piece.factor, Statute.charge, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    simp only [crit, Slate.bill, Finset.mul_sum, mul_ite, mul_zero]
  rw [← price]
  exact h.cost_tail r d' e ask

lemma flat_tail (c : ℝ) :
    TailLE (a.purse B (fun _ => c)) ⊥ (w.sigma * m.rules.crop.gross m.L) := by
  have mild := Farm.mild_of_weak h.weak
  have z : a.purse B (fun _ => 0) = ⊥ := Surface.env_free _ (fun _ _ => le_rfl)
  have g := h.tail r (m.rules.flat c) (m.rules.flat 0) 0 (h.claim _ _ (by
    rw [map_add, Statute.flat_cl, Statute.flat_cl, add_zero]))
  simp only [h.fee_flat, sub_zero, z] at g
  apply g.mono
  rw [Slate.bill, Statute.flat_cl, sub_zero, Farm.Crop.gross, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg w.sigma_pos.le (h.proper.honest.load_nonneg (mild _))

/-- Crude uniform bound to control all evaluations' array lengths. -/
lemma cost_le {g : a.Sky → ℝ}
    (forms : B.surface.Forms (a.purse B g) (a.lane a.bank) g)
    {c : ℝ} (nn : 0 ≤ c) (cap : ∀ x ∈ a.lane a.bank, g x ≤ c) :
    gap (a.purse B g) ⊥ ≤ c * (w.sigma * m.rules.crop.gross m.L) := by
  have f := h.forms r (m.rules.flat c)
  rw [h.fee_flat] at f
  refine (gap_mono_left (forms.mono f cap) _).trans ((h.flat_tail r c).gap_le nn ?_)
  exact (f c nn _).mpr (Surface.covers_free _ (fun _ _ => sub_nonpos.mpr le_rfl))

end Slate.Licensed
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
