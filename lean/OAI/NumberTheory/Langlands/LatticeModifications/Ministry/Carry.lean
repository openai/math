module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Hop

/-!
# Both pushes and pulls imply annual earnings

For the lower bound on costs, pull at the shifted price. Its deficit
tends to zero, but the whole width between source shelves is paid.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open PIT Supply Filter Pillar
open scoped Ac Topology

variable {I : Type}

lemma cash_min {U : UFrame I} {c : Cash U} {a b d : I → ℝ} {x : ℝ}
    (h : c.pays a x) (k : c.pays b 0)
    (t : ∀ᶠ i in U.f, a i ≤ d i + b i) : c.min x d := by
  unfold Cash.pays at h k
  have m := h.sub k
  rw [sub_zero] at m
  intro ε hε
  filter_upwards [m.eventually (lt_mem_nhds (sub_lt_self x hε)), t, c.pos] with i l t pos
  have u : x - ε ≤ d i / c.unit i :=
    l.le.trans (by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr t) pos.le)
  exact sub_le_iff_le_add.mp u

variable {σ : Type} {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {H : Type} [AddCommGroup H]
variable (q : Annual s p O H)

def Carries {Y : I → Tokens} (x : Button M Y) (j : H) (b : O.Fee) : Prop :=
  ∀ h A B m, q.Post h A m → q.Post (h + j) B m → Annual.Later s A Y B m →
    ∀ a, O.Valid a → O.Valid (a + b) →
      (q.cash m).pays (q.cost x j h A B a (a + b)) 0

variable {q}
variable {Y : I → Tokens} {x : Button M Y} {j : H} {b : O.Fee}

lemma earns_of_both (v : q.Valid) (S : O.Sound)
    (r : ∀ᶠ i in s.U.f, (M.bench i).rank (x i).carrier = 1)
    (c : Carries q x j b) (d : q.Detects x j b) : q.Earns x j b where
  rank := r
  clears h A B m src tgt later := by
    refine ⟨c _ _ _ _ src tgt later, ?_⟩
    intro a ha hb w hw
    have T := ha.shift S hw.le
    have add : addC a w + b = addC (a + b) w := funext fun _ => add_right_comm _ _ _
    have pull := d _ _ _ _ src tgt later _ T.valid (add.symm ▸ hb.valid.shift S hw.le)
    rw [add] at pull
    have strip := (v.stock _ _ _ src).shelf.strip a w hw ⟨ha.tick S, T.tick S, ha.weak⟩
    refine cash_min strip pull ?_
    filter_upwards [r] with i rank
    have eq := (q.G i).nick_wr (q.shelf h A a i) (q.shelf h A (addC a w) i) (x i).carrier
    change (q.G i).rank _ = 1 at rank
    rw [rank, mul_one] at eq
    erw [Annual.cost, Palet.fee, Palet.cost_nick]
    exact eq.ge.trans ((q.G i).nick_triangle _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
