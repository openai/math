module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.Audit.ClipWatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.ClipSplit
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Locker screenings in actual shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open scoped Ac
open Filter
open scoped _root_.Topology
open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Clip

namespace Scope

section One

open Audit

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
  {d e : {x : ℝ // 0 < x}} (h : d ≤ e) {X : A.armor.B.N}

private theorem trims {w} {S : (A.lamp w e).Cut X} {s}
    (t : Pair (A.lamp w e) (A.armor.lamp d) S s) : Trims A h S s := by
  induction t with
  | top => exact reduces_top ..
  | bot => unfold Trims; rw [Mor.push_bot, AF.sub_bot]
  | col f => exact trims_range A h (A.armor.B.F.map f)
  | sup _ _ a b => exact a.sup b

include h in
private theorem spends' : Spends (A.armor.lamp d) (A.armor.lamp e) := by
  rw [← A.lamp_self e]
  intro _ _ _ t
  exact (trims A h t).gap

end One

private theorem norm {d : ℝ} (hd : 0 < d) : (Cloud.normalize d : ℝ) = d := by
  rw [Cloud.normalize_pos hd]

private theorem norm_le {d e : ℝ} (hd : 0 < d) (le : d ≤ e) :
    Cloud.normalize d ≤ Cloud.normalize e :=
  show (Cloud.normalize d : ℝ) ≤ (Cloud.normalize e : ℝ) by
    rw [norm hd,norm (hd.trans_le le)]
    exact le

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

attribute [local instance] Podium.minusQ
open scoped WindowOp

abbrev bare (h : m.Warranty s l H) (d) := h.plate.actor.a.lamp (h.plate.win.view d)

theorem drop (h : m.Warranty s l H) {d e} (pos : 0 < d) (le : d ≤ e) {X Y}
    (f : Mor X Y) :
    (len _).rk ((bare h d).eval.map f) ≤ (len _).rk ((bare h e).eval.map f) :=
  m.A.op.armor_rk_cost_rise (norm_le pos le) (m.A.op.armor.B.F.map f)

theorem spends (h : m.Warranty s l H) {d e} (pos : 0 < d) (le : d ≤ e) :
    Audit.Spends (bare h d) (bare h e) :=
  spends' m.A.op (norm_le pos le)

theorem civil (h : m.Warranty s l H) : h.plate.win.Civil :=
  m.toPodium.civil _ h.rent

theorem clear (h : m.Warranty s l H) : h.plate.win.Clear :=
  m.toPodium.clear _ h.polished.full

variable (q : Lander.Shooting h.tape U y) {sta : PIT.Station I} {σ : Type} {O : Pillar.Orchard σ}
  (z : Audit sta q.h O) (deep : Tendsto q.e sta.U.f atTop)
include deep

theorem watches (d) (pos : 0 < d) :
    z.Watches d (fun _ => bare h d) := by
  filter_upwards [deep.eventually (eventually_ge_atTop d)] with i le
  let A := m.A.op
  let e := Cloud.normalize (q.e i)
  let w := Cloud.normalize q.W
  intro B C c t rb rc
  have seen : gap B (C ⊔ z.D d i) * (e : ℝ) = gap c t * d := by
    have v := gap_screen A (z.obj i) (norm_le pos le)
      (trims A _ (w := w) rb) (trims A _ (w := w) rc)
    rw [norm pos] at v
    exact v
  have budget : z.purse.unit i = sta.unit z.m i / e := by
    rw [z.budget, ← z.width i]
    change _ / ((e : ℝ) / w) / w = _
    rw [div_div, div_mul_cancel₀ _ w.prop.ne']
  rw [budget, div_div_eq_mul_div, seen, ← mul_div_assoc, mul_comm d]

theorem room (g f) (d : ℝ) (pos : 0 < d)
    (l r u v : ℚ) (uv : u < v) (vr : v ≤ r) :
    ∀ᶠ i in sta.U.f, (z.tile g f d i).Room l r u v := by
  let k (x : ℚ) := (x : ℝ)*d
  have h : 0 < k (r-u) := mul_pos
    (Rat.cast_pos.mpr (sub_pos.mpr (uv.trans_le vr))) pos
  filter_upwards [deep.eventually (eventually_ge_atTop (k (r-u)))] with i hi
  refine bar_room m.A.op (Cloud.normalize (q.e i)) (z.obj i) _ l r u v
    k (fun _ => rfl) (by simp [k]) ?_ ?_ ?_ ?_
  · exact mul_pos (Rat.cast_pos.mpr (sub_pos.mpr uv)) pos
  · exact mul_nonneg (Rat.cast_nonneg.mpr (sub_nonneg.mpr vr)) pos.le
  · simp only [k, Rat.cast_sub]; ring
  · rw [norm (h.trans_le hi)]
    exact hi

omit deep in
/-- Provide the year audit at any ready VP post. -/
@[instance_reducible]
def audit (pos : 0 < q.W) (le : ∀ i, q.W ≤ q.e i)
    (P : Custodian.Period sta q.h O) (w : P.W = q.W)
    (ready : P.Ready) {A n} (post : P.annual.Post 0 A n) :
    Audit sta q.h O where
  q := P
  A := A
  m := n
  ready := ready
  post := post
  valid i := ((civil h).civil pos (le i)).valid
  clear _ _ u := clear h _ u
  width i := ((civil h).civil pos (le i)).width.trans w.symm
  add i _ _ := ((civil h).civil pos (le i)).add
  tau i := by rw [w]; exact ((civil h).civil pos (le i)).tau

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.KH
