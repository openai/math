module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch.Image
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bud
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.Serre.Desc
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Recovering full expense from fog comparison

Through-fog isomorphism preserves short cost up to absolute `o(1)`
(even for unbounded costs). On thick operands recover full expense by
telescoping short costs of delayed defects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch

open PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} (s : Station I) {p : Lamps M}

section
variable [Serre.Available.{0}]

theorem fog_bill_iso (g : Fog I) {X Y : g.sky} (e : IsoA (g.F X) (g.F Y)) :
    Bud.lot g.U (g.cost X) = Bud.lot g.U (g.cost Y) := by
  have key {X Y : g.sky} {f : Mor X Y} (h : (g.F.map f).IsIso) :
      Bud.lot g.U (g.cost X) = Bud.lot g.U (g.cost Y) := by
    apply le_antisymm
    · have t : Bud.lot g.U (g.cost f.ker.obj) = _ :=
        (Bud.lot_eq_bill 0).mpr ((g.quo.map_monic_iff f).mp h.monic)
      have v := Bud.lot_mono (U := g.U) (Eventually.of_forall (g.cost_exact f.exact_ker))
      rwa [Bud.lot_add, t, map_zero, zero_add] at v
    · have t : Bud.lot g.U (g.cost f.range.quot) = _ :=
        (Bud.lot_eq_bill 0).mpr ((g.quo.map_epic_iff f).mp h.epic)
      have v := Bud.lot_mono (U := g.U) (Eventually.of_forall (g.cost_exact f.exact_range))
      rwa [Bud.lot_add, t, map_zero, add_zero] at v
  obtain ⟨Z,l,r,hl,f⟩ := g.quo.right_roof e.hom
  have il := g.quo.map_isIso hl
  exact (key il).symm.trans (key (f ▸ il.seq e.hom_isIso))

theorem fog_defect_iso (g : Fog I) {X Y : g.sky} (e : IsoA (g.F X) (g.F Y))
    {S T : ∀ i, Sb (X i)} {S' T' : ∀ i, Sb (Y i)}
    (a : e.hom.push (g.fuse.cut S) = g.fuse.cut S')
    (b : e.hom.push (g.fuse.cut T) = g.fuse.cut T') :
    Bud.lot g.U (g.cost fun i => (S i).defect (T i)) =
    Bud.lot g.U (g.cost fun i => (S' i).defect (T' i)) := by
  let l : g.fuse.Seam X (g.F Y) := ⟨e⟩
  change l.Cut S _ at a
  change l.Cut T _ at b
  exact fog_bill_iso g ((a.defect_iso b).some.trans (g.fuse.defect_iso S' T').some.symm)

end

private theorem shortYear {b : Bench} {q : Lamp b} {g : Holder q}
    (hp : q.Good) (hv : g.Valid) (sal : ∀ X (A : g.c.Cut X), g.sal A)
    (τ : g.alpha g.width = q.τ) {X} (A B : g.c.Cut X) (D) :
    gap A B * b.rank D / g.width -
        gap ((tau g.width _).push A) B * b.rank D / g.width =
    q.ν ((q.wr (g.showCut A) D).defect (q.wr (g.showCut B) D)) := by
  have pay (C : g.c.Cut X) :
      q.factor * len _ ((g.showCut C).defect (g.showCut B)) = gap C B / g.width := by
    rw [q.len_defect, mul_sub, ← hv.inf (sal ..) (sal ..), hv.length (sal ..),
      hv.length (sal ..), ← sub_div]
    rfl
  erw [hp.ν_defect_wr, q.ν_defect, mul_sub, ← τ, ← hv.push g.width (sal _ A),
    pay, pay]
  ring

open Depths

variable {X Y D E : Battery M} (h : Holders p)

/-- Expense amplified by battery D, in actual width units. -/
def spend (D : Battery M) (A C : h.Cuts X) :=
  Bud.lot s.U fun i => gap (A i) (C i) * (M.bench i).rank (D i) / (h i).width

/-- Contains a fixed-depth line. -/
def Wide (A : h.Cuts X) :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ i in s.U.f, h.line a X i ≤ A i

variable {s h} {A C : h.Cuts X} {B H : h.Cuts Y}

theorem Wide.inf (u : Wide s h A) (v : Wide s h C) : Wide s h (A ⊓ C) := by
  obtain ⟨a,ha,wa⟩ := u
  obtain ⟨b,-,wb⟩ := v
  refine ⟨max a b,ha.trans (le_max_left ..), ?_⟩
  filter_upwards [wa,wb] with i x y
  exact le_inf ((D_anti (mul_le_mul_of_nonneg_left (le_max_left a b) (h i).pos.le) _).trans x)
    ((D_anti (mul_le_mul_of_nonneg_left (le_max_right a b) (h i).pos.le) _).trans y)

theorem Wide.sup (u : Wide s h A) : Wide s h (A ⊔ C) := by
  obtain ⟨a,ha,wa⟩ := u
  exact ⟨a,ha,wa.mono fun _ x => x.trans le_sup_left⟩

theorem Wide.box (u : Wide s h A) (v : Wide s h B) : Wide s h (box h A B) := by
  obtain ⟨a,ha,wa⟩ := u
  obtain ⟨b,hb,wb⟩ := v
  refine ⟨a+b,add_nonneg ha hb, ?_⟩
  filter_upwards [wa,wb] with i x y
  have hp := (h i).pos.le
  change (h i).g.slice ((h i).width * (a+b)) (X i ⊗ₒ Y i) ≤ _
  rw [mul_add, ← (h i).g.rect_slice (mul_nonneg hp ha) (mul_nonneg hp hb)]
  exact (h i).g.rect_mono x y

theorem Wide.push (u : Wide s h A) {b} (hb : 0 ≤ b) : Wide s h (h.push b A) := by
  obtain ⟨a,ha,wa⟩ := u
  refine ⟨a+b,add_nonneg ha hb, ?_⟩
  filter_upwards [wa] with i x
  have hp := (h i).pos.le
  change (h i).g.slice _ _ ≤ _
  rw [mul_add, ← (h i).g.shift_slice (mul_nonneg hp ha) (mul_nonneg hp hb)]
  exact (h i).g.postpone_mono _ x

theorem Wide.pull (u : Wide s h A) {b} (hb : 0 ≤ b) : Wide s h (h.pull b A) := by
  obtain ⟨a,ha,wa⟩ := u
  refine ⟨a,ha,?_⟩
  filter_upwards [wa] with i x
  have hp := (h i).pos.le
  apply Mor.push_le_iff.mp
  change (h i).g.postpone _ ((h i).g.slice _ _) ≤ _
  rw [(h i).g.shift_slice (mul_nonneg hp ha) (mul_nonneg hp hb)]
  exact (D_anti (le_add_of_nonneg_right (mul_nonneg hp hb)) _).trans x

private theorem spent_tail (u : Wide s h C) :
    ∀ᶠ n : ℕ in atTop, spend s h D (h.push n A) C = 0 := by
  obtain ⟨a,-,wa⟩ := u
  filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
  refine (Bud.lot_congr ?_).trans Bud.lot_zero
  filter_upwards [wa] with i x
  have ge : a ≤ n := Nat.ceil_le.mp hn
  have le : h.push n A i ≤ C i :=
    calc _ ≤ (h i).g.postpone ((h i).width * n) ⊤ := (h i).g.postpone_mono _ le_top
         _ ≤ _ := by
            rw [(h i).g.postpone_top]
            exact (D_anti (mul_le_mul_of_nonneg_left ge (h i).pos.le) _).trans x
  rw [gap_eq_zero.mpr le, zero_mul, zero_div]

private theorem step (hc : CleanYears s h) :
    spend s h D A C -
      spend s h D (fun i => (tau (h i).width _).push (A i)) C =
      Bud.lot s.U ((air s p).cost fun i =>
        (trail (raw h A) D i).defect (trail (raw h C) D i)) := by
  rw [spend, spend, ← Bud.lot_sub]
  apply Bud.lot_congr
  filter_upwards [hc] with i ⟨hp,v,sal,t⟩
  erw [Fog.cost, show (air s p).u i = 1 from rfl, div_one]
  exact shortYear hp v sal t _ _ _

private theorem push0 : h.push 0 A = A := by
  funext i
  rw [Holders.push, mul_zero, tau_zero, Mor.aid_push]

private theorem push_succ (n : ℕ) :
    h.push n.succ A =
      fun i => (tau (h i).width _).push (h.push n A i) := by
  funext i
  change (h i).g.postpone ((h i).width * n.succ) (A i) = _
  rw [Nat.cast_succ, mul_add, mul_one,
    (h i).g.postpone_add (mul_nonneg (h i).pos.le (Nat.cast_nonneg n)) (h i).pos.le]
  rfl

theorem Same.spend [Serre.Available.{0}] {e : Ship s p X D Y E}
    (m : Same h e A B) (k : Same h e C H) (hc : CleanYears s h)
    (u : Wide s h C) (v : Wide s h H) :
    spend s h D A C = spend s h E B H := by
  obtain ⟨n,x,y⟩ := ((spent_tail (A := A) (D := D) u).and
    (spent_tail (A := B) (D := E) v)).exists
  have j := x.trans y.symm
  clear x y
  induction n with
  | zero => simpa only [Nat.cast_zero,push0] using j
  | succ n ih =>
    apply ih
    rw [push_succ, push_succ] at j
    have psh : Same h e (h.push n A) (h.push n B) :=
      m.push hc (fun i => (h i).width * n)
    refine (show ∀ {a b c d : Bud s.U}, c = d → a - c = b - d → a = b from
      by rintro _ _ _ _ rfl; exact sub_left_inj.mp) j ?_
    rw [step hc, step hc]
    exact fog_defect_iso (air s p) e psh k

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch
