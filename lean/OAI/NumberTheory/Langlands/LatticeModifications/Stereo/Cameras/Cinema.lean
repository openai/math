module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Capture
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Store

/-!
# Raw-word charge estimates against a family of tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Almanac Filter Topology

variable {I : Type} {U : UFrame I} {L : I → Type}
  [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]

abbrev Cameras (L : I → Type) := ∀ i, Camera (L i)

namespace Cameras

variable (c : Cameras L)

abbrev Target := ∀ i, (c i).Target

abbrev shoot (p : ∀ i, L i) : c.Target := fun i => (c i).shoot (p i)

def Miss (U : UFrame I) (k : c.Target) (p : ∀ i, L i) (r : ℝ) : Prop :=
  Cost U.f (fun i => (c i).miss (k i) (p i)) r

def Buys (U : UFrame I) (k : c.Target) (r : ℝ) : Prop :=
  Cost U.f (fun i => gap ⊤ (k i)) r

structure Well (T : Tariff U L) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  fee : ∀ᶠ i in U.f, 0 < T.fee i
  good : ∀ᶠ i in U.f, (c i).Good
  scalar : Tendsto (fun i => T.fee i * (c i).zoom) U.f (𝓝 m)

variable {c} {p q : ∀ i, L i} {k : c.Target} {T : Tariff U L} {m r a : ℝ}

namespace Well

variable (h : c.Well T m)

include h

theorem scale {f : I → ℝ} (e : Tendsto (fun i => f i / T.fee i) U.f (𝓝 r)) :
    Tendsto (fun i => f i * (c i).zoom) U.f (𝓝 (r * m)) := by
  refine (e.mul h.scalar).congr' ?_
  filter_upwards [h.fee] with _ a using
    by rw [← mul_assoc, div_mul_cancel₀ _ a.ne']

theorem charge (x : c.Miss U k p a) (y : c.Buys U k r) {P} (z : T.Tracks p P) :
    Charge U.f k (c.shoot p) (2 * a + r - rk P * m) :=
  (((Cost.twice x).add y).sub (h.scale z.tendsto_rk)).smaller
    (h.good.mono fun _ g => g.shot ..)

theorem gross (m0 : 0 < m) (x : c.Miss U k p 0) (y : c.Buys U k (r * m)) :
    Cost U.f (fun i => rk (p i) / T.fee i) r := by
  have w := ((Cost.twice x).add y).div h.scalar m0
  rw [mul_zero, zero_add, mul_div_cancel_right₀ _ m0.ne'] at w
  apply w.smaller
  filter_upwards [h.good, h.fee, (tendsto_order.mp h.scalar).1 _ m0] with i g a b
  rw [le_div_iff₀ b, ← mul_assoc, div_mul_cancel₀ _ a.ne']
  exact sub_nonneg.mp ((rdist_nonneg ..).trans (g.shot (k i) (p i)))

theorem black : c.Miss U k ⊥ 0 :=
  (Cost.const _).smaller (h.good.mono fun _ g => (g.black _).le)

theorem join (x : c.Miss U k p 0) (y : c.Miss U k q 0) :
    c.Miss U k (p ⊔ q) 0 :=
  ((Cost.add x y).relax (add_zero _).le).smaller (h.good.mono fun _ g => g.sup ..)

theorem span {D : Type*} (v : D → ∀ i, L i) (x : ∀ d, c.Miss U k (v d) 0)
    (s : Finset D) :
    c.Miss U k (fun i => s.sup fun d => v d i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact h.black
  | insert _ _ _ ih =>
    simp only [Finset.sup_insert]
    exact h.join (x _) ih

theorem via (x : c.Miss U k p a) {P Q} (px : T.Tracks p P) (qx : T.Tracks q Q) :
    c.Miss U k q (a + gap Q P * m) :=
  (Cost.add x (Cost.of_tendsto (h.scale (qx.tendsto_gap px)))).smaller
    (h.good.mono fun _ g => g.regret ..)

theorem bill [U.CI] {D : Type*} {v : D → ∀ i, L i} {V : D → T.Space}
    (x : c.Buys U k (r * m)) (y : ∀ d, c.Miss U k (v d) 0)
    (z : ∀ d, T.Tracks (v d) (V d)) (b : Stores V r)
    {Q} (qx : T.Tracks q Q) (u : store V ≤ Q) (a : rk Q ≤ r) :
    Charge U.f k (c.shoot q) (2 * (r - rk (store V)) * m) := by
  have cg : Continuous (gap Q) :=
    continuous_gap.comp (continuous_const.prodMk continuous_id)
  have e : c.Miss U k q (0 + gap Q (store V) * m) := by
    apply Cost.of_limit (tendsto_const_nhds.add
      ((cg.tendsto _ |>.comp b.tends).mul_const m))
    exact Eventually.of_forall fun s =>
      h.via (h.span v y s) (Tariff.Tracks.finset_sup (fun d _ => z d)) qx
  apply (h.charge e x qx).relax
  rw [gap, inf_eq_right.mpr u]
  linarith only [mul_le_mul_of_nonneg_right a h.nonneg]

end Well
end Cameras

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
