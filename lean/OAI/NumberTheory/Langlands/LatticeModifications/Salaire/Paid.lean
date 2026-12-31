module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear.GearFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Desc
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dichotomy
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
Same-fee tapes on occupied packets are paid, using the year-order dichotomy.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

private theorem total_zero {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C) (X Y : ∀ i, C i) :
    P.totalMap X Y (fun _ => 0) = 0 := by
  unfold ULPlan.totalMap
  split
  · rw [P.map_zero, Mor.zero_seq, Mor.seq_zero]
  · rfl

private lemma meal_zero {M : Machine I} (v : Viewer M) {a b} (f : MX M a b) (h : f.Same U 0) :
    mealMap U v.lamp (f.tape v.mask) = 0 := by
  unfold mealMap
  refine (ULPlan.totalMap_congr _ ?_).trans (total_zero ..)
  filter_upwards [h] with i hi
  change (v.lamp i).eye.map (M.fire i (f.val i (v.mask i))) = 0
  erw [hi, M.fire_zero, Bench.Eye.map_zero]

open Cache.Freight
namespace Gear
variable (k : Gear x U m Y) (g : Payee x U m Y) (a : g.Seed) {q q' : g.Packet}

lemma meal_zero_packet (f : q ⟶ q') (h : (g.E.program.rep f).Same U 0) :
    mealMap U g.p (k.tape g a f) = 0 := by
  let p := (g.B.context a).sheet.box
  let t := (g.E.program.rep f).wl p
  have ht : t.Same U 0 := by simpa using h.wl p
  cases k with
  | unary => exact meal_zero g.v _ ht
  | @pair X Z e d P w i l sw =>
    cases d
    · exact meal_zero g.v (t.wl P) (by simpa using ht.wl P)
    · exact meal_zero g.v (t.wr P) (by simpa using ht.wr P)

def year (q : g.Packet) :=
  let y := (g.plate a q).tag.year
  match k with
  | .unary => y
  | .pair (i := i) _ _ _ => i + y

lemma wave_year (s : Staffed x U m Y) (h : Y.White (g.width a q)) :
    Wave x U m k.face (k.joint g a q) (k.width g a q) (k.year g a q) (k.mass g a q) := by
  cases k with
  | unary => exact g.wave s h
  | pair e d sw =>
    unfold width
    rw [pair_width]
    exact e.merge d sw (g.wave s h)

lemma ordered (h : UpFee g.E.st (q'.val.tag - q.val.tag)) :
    k.width g a q ≤ k.width g a q' ∧
    (∀ᶠi in U.f, k.year g a q i ≤ k.year g a q' i) := by
  obtain ⟨w, y⟩ := h.le
  constructor
  · unfold width
    have z : g.width a q ≤ g.width a q' := add_le_add le_rfl w
    cases k with
    | unary => exact z
    | pair =>
      rw [pair_width, pair_width]
      exact add_le_add le_rfl z
  · filter_upwards [y] with i h
    have z : (g.plate a q).tag.year i ≤ (g.plate a q').tag.year i := add_le_add le_rfl h
    cases k with
    | unary => exact z
    | pair => exact add_le_add le_rfl z

theorem paid {Z : Type} [GeneralizedBooleanAlgebra Z]
    (s : Staffed x U m Y)
    (asc : Ascending g.E.st g.orders)
    {w : Wage U g.p Z} {r} (pay : Wage.Pays (m.station U k.face) w r)
    (hq : Y.White (g.width a q)) (hq' : Y.White (g.width a q'))
    {b} (p : w.pose (k.width g a q) b) (p' : w.pose (k.width g a q') b)
    (f : q ⟶ q') :
    w.Paid (k.width g a q) b (k.width g a q') b (k.tape g a f) := by
  rcases Edict.dichotomy (e := g.E) asc q'.ok (g.E.program.go_rep f) with zero|order
  · constructor
    · intro z
      rw [k.meal_zero_packet g a f zero, Mor.zero_push]
      exact bot_le
    · rw [k.meal_zero_packet g a f zero, Mor.zero_push]
      exact bot_le
  · obtain ⟨u, v⟩ := k.ordered g a order
    exact pay.sends p (k.wave_year g a s hq) p' (k.wave_year g a s hq') u v _

end Gear

theorem ascending_bare (mode : Seal.Mode) :
    Ascending (Payee.bare x U m Y mode).E.st (Payee.bare x U m Y mode).orders := by
  let st := m.station U Y
  let o := bareOffice Y (x.viewer m)
  have p : o.Approves st st.Open (bareHead Y) (Payee.bare x U m Y mode).orders :=
    ⟨fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩
  exact p.ascending

end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
