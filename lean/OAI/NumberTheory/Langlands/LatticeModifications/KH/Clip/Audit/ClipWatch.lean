module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.Audit.ClipRay

/-!
# Screenings at positive depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

namespace Audit
open PIT

/-- Pairs of cuts stitched from common passive columns. -/
inductive Pair {B : Bench} (p n : Lamp B) {X} : p.Cut X → n.Cut X → Prop
  | top : Pair p n ⊤ ⊤
  | bot : Pair p n ⊥ ⊥
  | col {Y} (f : Mor Y X) : Pair p n (p.eval.map f).range (n.eval.map f).range
  | sup {u v t w} : Pair p n u v → Pair p n t w → Pair p n (u ⊔ t) (v ⊔ w)

open Supply PIT Pillar

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {h : Holders p} {σ : Type} {O : Orchard σ}
variable (z : Audit s h O)

def Watches (d : ℝ) (n : Lamps M) : Prop :=
  ∀ᶠ i in s.U.f, ∀ {B C : (p i).Cut (z.obj i)} {b t},
    Pair (p i) (n i) B b → Pair (p i) (n i) C t →
    gap B (C ⊔ z.D d i) / z.purse.unit i = d * (gap b t / s.unit z.m i)

def Spends {B : Bench} (n p : Lamp B) :=
  ∀ {X} {u : p.Cut X} {v}, Pair p n u v → gap ⊤ u ≤ gap ⊤ v

abbrev take (g : Paycheck.Award M) (n : Lamps M) (y : ℚ) (i) : (n i).Cut (z.obj i) :=
  (g.plate n y).cut i (z.A i)

variable {z} {g : Paycheck.Award M} {n : Lamps M} {d r : ℝ} {y w : ℚ}

theorem Watches.rate (h : z.Watches d n)
    (t : Tendsto (fun i => gap ⊤ (z.take g n y i) / s.unit z.m i) s.U.f (𝓝 r)) :
    z.purse.pays (fun i => gap ⊤ (z.wall g y d i)) (d*r) := by
  refine (t.const_mul d).congr' ?_
  filter_upwards [h] with i k
  exact (k .top (.col _)).symm

theorem Watches.anti {g' : Paycheck.Award M} (h : z.Watches d n)
    (t : Tendsto (fun i => gap (z.take g' n w i) (z.take g n y i) / s.unit z.m i) s.U.f (𝓝 0)) :
    z.purse.Light (z.K g' w) (z.wall g y d) := by
  have t := t.const_mul d
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [h] with i k
  exact (k (.col _) (.col _)).symm

theorem Watches.price (h' : z.Watches z.q.W n)
    (t : Tendsto (fun i => gap (z.take g n y i) ⊥ / s.unit z.m i) s.U.f (𝓝 r)) :
    (h.cash s z.m).pays
      (fun i => gap ((g.panel h y).cut i (z.A i)) ((Paycheck.deep h).cut i (z.A i))) r := by
  refine t.congr' ?_
  filter_upwards [h'] with i k
  have e := z.seen_gap i ((g.panel h y).on z.A) ((Paycheck.deep h).on z.A)
  rw [z.seen_K, z.seen_deep] at e
  have b : Pair (p i) (n i) (z.K g y i) (z.take g n y i) := .col _
  have c := k b .bot
  rw [bot_sup_eq, e] at c
  rw [h.cash_unit, z.width, div_mul_eq_div_div_swap,
    eq_div_iff z.pos.ne', mul_comm _ z.q.W]
  exact c.symm

theorem Watches.split {g' : Paycheck.Award M} {m : Lamps M} (h : z.Watches d n)
    (pos : 0 < d)
    (t : z.purse.Light ⊤ (z.wall g y d ⊔ z.wall g' y d))
    (high : ∀ᶠ i in s.U.f, Spends (n i) (m i)) :
    Tendsto (fun i => gap ⊤ (z.take g m y i ⊔ z.take g' m y i) / s.unit z.m i) s.U.f (𝓝 0) := by
  have t := Tendsto.div_const t d
  rw [zero_div] at t
  apply squeeze_zero' ?_ ?_ t
  · exact .of_forall fun _ => div_nonneg (gap_nonneg ..) (Scale.unit_pos ..).le
  filter_upwards [h, high] with i k hi
  have e := k .top (show Pair _ _ (z.K g y i ⊔ z.K g' y i)
    (z.take g n y i ⊔ z.take g' n y i) from .sup (.col _) (.col _))
  change _ ≤ gap ⊤ ((z.K g y i ⊔ z.D d i) ⊔ (z.K g' y i ⊔ z.D d i)) / _ / _
  rw [sup_sup_sup_comm, sup_idem, e, mul_div_cancel_left₀ _ pos.ne']
  exact div_le_div_of_nonneg_right (hi (.sup (.col _) (.col _))) (Scale.unit_pos ..).le

end Audit
end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
