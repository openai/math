module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Selection
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
public import OAI.NumberTheory.ShaFiniteness.Ops.Term

/-!
# Product compatibility of blends of prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
open OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace Pre
variable {s : Site w B} (P : Pre s)

/-- A price compatible with block structure. -/
structure Compatible (p : (V → s.X) → s.X) : Prop extends PriceLaw w s.meter p where
  on_block {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → P.block.On A (p x)
  add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    p (fun v => cadd (x v) (y v)) = cadd (p x) (p y)

lemma compatible_leaf (q : ℚ) : P.Compatible (fun x => s.leaf x q) := by
  have h := scale_pos q
  have i := inv_pos.mpr h
  unfold Site.leaf
  refine { zero := ?_, lip := ?_, mono := ?_, cash := ?_, trace := ?_,
           act := ?_, diag := ?_, on_block := ?_, add := ?_ }
  · simp [← Pi.zero_def, s.law.zero]
  · intro x y
    rw [dist_dil i.le]
    refine (mul_le_mul_of_nonneg_left (s.law.lip _ _) i.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by rw [dist_dil h.le]; apply le_of_eq; field_simp
  · exact fun _ _ xy => dil_mono _ (s.law.mono (fun v => dil_mono _ (xy v)))
  · intro x r
    simp only [dil_shift h.le]
    rw [s.law.cash, dil_shift i.le, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by field_simp
  · intro x
    rw [len_dil i.le, s.law.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [len_dil h.le]; field_simp
  · intro x g
    simp only [Meter.act, ← gateAct_dil]
    rw [s.law.act, gateAct_dil]
  · intro z
    obtain ⟨y,_,ey⟩ := (s.meter.ch_eval z.on_univ).dil (scale q)
    dsimp only
    rw [← ey, s.law.diag, ey, inv_dil_dil h]
  · intro A x hx
    exact (P.price_on (fun v => (hx v).dil _)).dil _
  · intro A D dis x y hx hy
    simp only [dil_cadd]
    rw [P.price_add dis (fun v => (hx v).dil _) (fun v => (hy v).dil _), dil_cadd]

variable {P} {p : (V → s.X) → s.X}

lemma Compatible.chord (hp : P.Compatible p)
    {q} (hq : P.Compatible q) (t : unitInterval) :
    P.Compatible (fun x => chord (p x) (q x) t) where
  zero := by rw [hp.zero, hq.zero, chord_same]
  lip x y := by
    refine (dist_chord_le ..).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hp.lip x y) (sub_nonneg.mpr t.2.2),
      mul_le_mul_of_nonneg_left (hq.lip x y) t.2.1]
  mono _ _ h := chord_mono (hp.mono h) (hq.mono h) _
  cash x r := by rw [hp.cash, hq.cash, shift_chord]
  trace x := by rw [len_chord, hp.trace, hq.trace]; ring
  act x g := by rw [hp.act, hq.act]; exact (gateAct_chord ..).symm
  diag z := by rw [hp.diag, hq.diag, chord_same]
  on_block h := (hp.on_block h).chord (hq.on_block h) t
  add h _ _ hx hy := by
    rw [hp.add h hx hy, hq.add h hx hy]
    exact P.block.chord_add h (hp.on_block hx) (hp.on_block hy) (hq.on_block hx) (hq.on_block hy) t

lemma compatible_blend (P : Pre s) (t : Blend ℚ) :
    P.Compatible (fun x => t.eval (s.leaf x)) := by
  induction t with
  | leaf q => exact P.compatible_leaf q
  | fork _ _ t hl hr => exact hl.chord hr t

lemma compatible_limit {ι : Type*} {f : Filter ι} [f.NeBot]
    {q : ι → (V → s.X) → s.X} (hq : ∀ i, P.Compatible (q i))
    (lim : ∀ x, Tendsto (q · x) f (𝓝 (p x))) :
    P.Compatible p where
  zero := tendsto_nhds_unique_of_eventuallyEq (lim 0) tendsto_const_nhds
    (.of_forall fun i => (hq i).zero)
  lip x y := le_of_tendsto' ((lim x).dist (lim y)) (fun i => (hq i).lip x y)
  mono _ _ h := le_of_tendsto_of_tendsto' (lim _) (lim _) (fun i => (hq i).mono h)
  cash x r := tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim x).shift tendsto_const_nhds)
    (.of_forall fun i => (hq i).cash x r)
  trace x := tendsto_nhds_unique_of_eventuallyEq (lim x).len tendsto_const_nhds
    (.of_forall fun i => (hq i).trace x)
  act x g := tendsto_nhds_unique_of_eventuallyEq (lim _)
    (((isometry_gateAct _ g).continuous.tendsto _).comp (lim x)) (.of_forall fun i => (hq i).act x g)
  diag z := tendsto_nhds_unique_of_eventuallyEq (lim _) tendsto_const_nhds
    (.of_forall fun i => (hq i).diag z)
  on_block h := (P.block.on_closed _).mem_of_tendsto (lim _) (.of_forall fun i => (hq i).on_block h)
  add h x y hx hy := tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim x).cadd (lim y))
    (.of_forall fun i => (hq i).add h hx hy)

end Pre
end Tensor
end OAI.NumberTheory.ShaFiniteness
