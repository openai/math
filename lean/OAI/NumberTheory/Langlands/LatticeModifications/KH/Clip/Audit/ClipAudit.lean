module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

/-!
# VP stock at a marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology
open Supply PIT Pillar

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {h : Holders p} {σ : Type} {O : Orchard σ}

/-- A year series (fixed frame, marker, word) audited by a loose period.
Particular to lockers at a common positive nominal width. -/
structure Audit (s : Station I) (h : Holders p) (O : Orchard σ) where
  q : Custodian.Period s h O
  A : I → Tokens
  m : I → Marker
  ready : q.Ready
  post : q.annual.Post 0 A m
  valid (i) : (h i).Valid
  clear (i) {Y} (u : (h i).c.Cut Y) : (h i).sal u
  width (i) : (h i).width = q.W
  add (i) {a b} : 0 ≤ a → 0 ≤ b → ∀ Y,
    ((h i).alpha (a+b)).app Y =
      ((h i).alpha a).app Y ≫ₐ ((h i).alpha b).app Y
  tau (i) : (h i).alpha q.W = (p i).τ

namespace Audit

variable (z : Audit s h O)

abbrev purse := z.q.annual.cash z.m

abbrev obj (i) := M.V i (z.A i)
abbrev Cuts := ∀ i, (p i).Cut (z.obj i)
abbrev Gears := ∀ i, (h i).c.Cut (z.obj i)

abbrev seen (u : z.Gears) : z.Cuts := fun i => (h i).showCut (u i)
abbrev K (g : Paycheck.Award M) (y : ℚ) : z.Cuts := fun i => (g.plate p y).cut i (z.A i)
abbrev V (a : O.Fee) := z.q.annual.shelf 0 z.A a
abbrev bar (d : ℝ) (i) := ((h i).alpha d).app ((p i).eval (z.obj i))
abbrev act (d : ℝ) (u : z.Cuts) : z.Cuts := fun i => (z.bar d i).push (u i)
abbrev D (d : ℝ) : z.Cuts := z.act d ⊤

theorem pos : 0 < z.q.W := z.ready.valid.window

theorem budget (i) :
    z.purse.unit i = s.unit z.m i / (p i).factor / z.q.W := by
  have r : 0 < z.q.W⁻¹ := inv_pos.mpr z.pos
  change (costCash s p z.m).unit i * (if 0 < z.q.W⁻¹ then z.q.W⁻¹ else 1) = _
  have b : 0 < s.unit z.m i / (p i).factor :=
    div_pos (Scale.unit_pos ..) (p i).pos
  rw [ite_eq_left r]
  simp only [costCash, b, ↓reduceIte]
  exact (div_eq_mul_inv ..).symm

theorem coin :
    ∀ᶠ i in s.U.f, (z.q.coin z.A).unit i = s.unit z.m i := by
  filter_upwards [(z.ready.reliable.post z.post).2.1] with i hi
  refine hi.trans ?_
  change _ * ((h i).width / z.q.W) * ((p i).factor / (p i).factor) = _
  rw [z.width, div_self z.pos.ne', div_self (p i).pos.ne', mul_one, mul_one]

theorem seen_gap (i) (u w : z.Gears) :
    gap (z.seen u i) (z.seen w i) / z.purse.unit i =
      gap (u i) (w i) / s.unit z.m i := by
  have rk' (a : (h i).c.Cut (z.obj i)) :
      (p i).factor * rk ((h i).showCut a) = rk a / z.q.W := by
    rw [← z.width i]
    exact (z.valid i).length (z.clear i _)
  have e := (z.valid i).inf (z.clear i (u i)) (z.clear i (w i))
  have g : (p i).factor * gap (z.seen u i) (z.seen w i) = gap (u i) (w i) / z.q.W := by
    unfold gap seen
    rw [← e, mul_sub, rk', rk', sub_div]
  rw [z.budget, div_div_eq_mul_div, div_div_eq_mul_div,
    mul_right_comm, mul_comm _ (p i).factor, g, div_mul_cancel₀ _ z.pos.ne']

set_option backward.isDefEq.respectTransparency.types false in
theorem seen_light (u w : z.Gears) :
    z.purse.Light (z.seen u) (z.seen w) ↔ (z.q.coin z.A).Light u w := by
  apply tendsto_congr'
  filter_upwards [z.coin] with i hi
  rw [z.seen_gap, hi]

theorem seen_sup (u w : z.Gears) : z.seen (u ⊔ w) = z.seen u ⊔ z.seen w :=
  funext fun i => (z.valid i).sup (z.clear i _) (z.clear i _)

theorem seen_inf (u w : z.Gears) : z.seen (u ⊓ w) = z.seen u ⊓ z.seen w :=
  funext fun i => (z.valid i).inf (z.clear i _) (z.clear i _)

theorem seen_K (g : Paycheck.Award M) (y : ℚ) : z.seen ((g.panel h y).on z.A) = z.K g y := by
  funext i
  change (h i).showCut (((h i).c.ev.map _).range) = ((p i).eval.map _).range
  have e := (z.valid i).map (g.f i y (z.A i)) (z.clear i ⊤)
  unfold Palet.map at e
  rwa [(z.valid i).top, Mor.push_top, Mor.push_top] at e

theorem seen_push (u : z.Gears) :
    z.seen (fun i => (Tau.tau (h i).width _).push (u i)) = z.act z.q.W (z.seen u) := by
  funext i
  rw [seen, z.width i]
  exact (z.valid i).push _ (z.clear i _)

theorem seen_deep : z.seen ((Paycheck.deep h).on z.A) = z.D z.q.W := by
  have e := z.seen_push ⊤
  rw [show z.seen ⊤ = ⊤ from funext fun i => (z.valid i).top _] at e
  simp only [Pi.top_apply, Mor.push_top] at e
  exact e

include z in
theorem sound : O.Sound := z.ready.reliable.sound

theorem fromDrop {u w : z.Cuts}
    (h : z.purse.pays (fun i => @drop (z.q.annual.shop i) _ (u i) (w i)) 0) :
    z.purse.Light u w := by
  simp only [Cash.Light, gap_eq]
  exact h

variable {a b : O.Fee} {d e : ℝ}

theorem tick (ha : O.Valid a) : O.Tick ⊤ (z.q.z z.A) a :=
  ha.tick z.sound z.post.ok.2

theorem V_anti (ha : O.Valid a) (hb : O.Valid b) (ab : a ≤ b) :
    z.purse.Light (z.V b) (z.V a) :=
  z.fromDrop ((z.ready.valid.stock _ _ _ z.post).shelf.anti a b (z.tick ha) (z.tick hb) ab)

theorem V_zero : z.purse.Light ⊤ (z.V 0) := z.fromDrop (z.ready.whole.start z.post)

theorem V_move (ha : O.Valid a) (hd : 0 ≤ d) :
    z.purse.Light (z.act d (z.V a)) (z.V (addC a d)) ∧
    z.purse.Light (z.V (addC a d)) (z.act d (z.V a)) ∧
    z.purse.Light (fun i => (z.bar d i).pull (z.V (addC a d) i)) (z.V a) := by
  have t := z.ready.mirror z.post a ha d hd
  dsimp only at t
  rw [show z.q.scalar d = (fun i => (h i).alpha d) from funext fun i => by
    unfold Custodian.Period.scalar
    rw [z.width, mul_div_cancel₀ _ z.pos.ne']] at t
  exact ⟨z.fromDrop t.1, z.fromDrop t.2.1, z.fromDrop t.2.2⟩

theorem bar_le (d) (U : z.Cuts) (i) :
    z.act d U i ≤ U i := by
  unfold act
  have t : (U i).incl ≫ₐ z.bar d i = ((h i).alpha d).app _ ≫ₐ (U i).incl :=
    ((h i).alpha d).natural (U i).incl
  rw [← (U i).range_incl, ← Mor.range_seq, t]
  exact Mor.range_seq_le ..

theorem act_add (hd : 0 ≤ d) (he : 0 ≤ e) (u : z.Cuts) :
    z.act (d+e) u = z.act e (z.act d u) := by
  funext i
  unfold act bar
  rw [z.add i hd he, Mor.seq_push]

theorem D_anti (hd : 0 ≤ d) (le : d ≤ e) :
    z.D e ≤ z.D d := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le le
  unfold D
  rw [z.act_add hd ht]
  exact z.bar_le _ _

theorem floor (hd : 0 ≤ d) :
    z.purse.Light (z.D d) (z.V (addC 0 d)) ∧ z.purse.Light (z.V (addC 0 d)) (z.D d) :=
  ⟨(z.V_zero.push _).trans (z.V_move .zero hd).1,
    (z.V_move .zero hd).2.1.trans ((Cash.light_of_le (.of_forall fun _ => le_top)).push _)⟩

theorem broaden_embed {u : z.Cuts} (ha : O.Valid a)
    (hd : 0 ≤ d) (le : d ≤ e)
    (h : z.purse.Light (u ⊓ z.D e) (z.act e (z.V a))) :
    z.purse.Light (u ⊓ z.D d) (z.V (addC a d)) := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le le
  have f : z.purse.Light (z.act t (u ⊓ z.D d)) (u ⊓ z.D (d+t)) := by
    apply Cash.light_of_le
    unfold D
    rw [z.act_add hd ht]
    exact .of_forall fun i => le_inf ((z.bar_le _ _ i).trans inf_le_left)
      ((z.bar _ _).push_mono inf_le_right)
  have p := (f.trans h).trans (z.V_move ha (hd.trans le)).1
  rw [Orchard.addC_add] at p
  exact ((Cash.light_gc ..).mp p).trans (z.V_move (ha.shift z.sound hd) ht).2.2

end Audit
end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
