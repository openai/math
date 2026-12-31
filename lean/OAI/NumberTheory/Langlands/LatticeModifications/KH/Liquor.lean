module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Juice
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost

/-!
# Specialized length of ticket bouquets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

open Low
attribute [local instance] Podium.minusQ
open scoped WindowOp

section
omit [GenericKit] [VelocityKit]
variable (d : Podium B) (v : Size) {X : d.armor.B.N}

lemma widen_top :
    d.widen v (X := X) ⊤ = ⊤ :=
  (d.A.op.widen v).app_top

lemma widen_inf (a b : Sb ((d.armor.eye v).eval X)) :
    d.widen v (a ⊓ b) = d.widen v a ⊓ d.widen v b :=
  (d.A.op.widen v).app_inf a b

lemma widen_rk (a : Sb ((d.armor.eye v).eval X)) : rk (d.widen v a) / v = rk a := by
  have e := (d.A.op.widen v).rk_app a
  change rk (d.widen v a) / v = rk a / (d.armor.port v).W at e
  rw [show (d.armor.port v).W = 1 from d.armor.w v, div_one] at e
  exact e

lemma widen_col (a : Sb ((d.armor.eye v).eval X)) : gap ⊤ (d.widen v a) / v = gap ⊤ a := by
  rw [gap, gap, top_inf_eq, top_inf_eq, ← widen_top d v, sub_div,
      widen_rk,widen_rk]

end


variable (h) {M : Type}

lemma bouquet (v : Size) (w : Sigils) (L : Finset M) (x : M → m.outpost.Cuts S w) :
    gap ⊤ (L.inf fun k => m.ticket h.polished b v w (x k)) =
      (rk (L.sup fun k => genRed v (x k)) / v) * (B.fuel S).ribbon w := by
  let door := m.gate h.polished.back
  let stamp := m.stamp h.polished.back h.tuned v.property w
  have pair :
      door.Pair v.property (X := m.step b w)
        (stamp.sp (L.sup fun k => genRed v (x k)))
        (m.widen v (L.inf fun k => m.ticket h.polished b v w (x k))) := by
    classical
    induction L using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, stamp.sp_bot,Finset.inf_empty,widen_top]
      exact door.top ..
    | @insert i _ _ ih =>
      rw [Finset.sup_insert,stamp.sp_sup,Finset.inf_insert,widen_inf,
          m.widen_ticket]
      exact door.inf (m.pair_coin _ _ _ _ _
        ((m.issuer h.polished).pair v.property (x i)).on) ih
  have cg := (door.top ..).gap pair
  rw [← stamp.sp_bot,stamp.gap_sp] at cg
  have cf : stamp.factor = (B.fuel S).ribbon w := m.stamp_factor ..
  erw [← widen_col _ v,cg,cf,gap,inf_bot_eq,Sb.rk_bot,sub_zero,mul_comm,mul_div_right_comm]



variable {h} [Fintype M] {j : ℕ} {v : Stay h.plate U y}
    {A : I → Tokens} {n : I → Marker}

namespace Stay
section

variable {i : I} (g : v.Charges A n i)
include g

lemma Charges.bouquet (φ : M → Fleck (fun i => (v.T i).venue) j)
    (z : ℚ) (e : I → ℝ) (pos : 0 < e i) :
    gap ⊤ (Finset.univ.inf fun k => v.tag A e (v.sign (φ k) z) i) /
      v.sta.unit n i = juice m v.T φ z e i (v.letters A i) := by
  rw [juice, ← g.agree, ← g.normalize]
  let x : M → m.outpost.Cuts S (v.actualWord A i) := fun k => v.sign (φ k) z i _
  have cv : (Cloud.normalize (e i) : ℝ) = e i := by rw [Cloud.normalize,dite_eq_left pos]
  exact congrArg (· / v.sta.unit n i)
    ((KH.bouquet h (Cloud.normalize (e i)) _ Finset.univ x).trans (by rw [cv]))

end

variable (v) (φ : M → Fleck (fun i => (v.T i).venue) j) (z : ℚ) (e : I → ℝ)

/-- Meet of the activated highs. -/
abbrev basin : PIT.Plate (v.lamps e) :=
  fun i A => Finset.univ.inf fun k => v.brow e (waxSeal m v.T (φ k)) z i A

variable {v} [PrintedKit] {i : I} (g : v.Charges A n i)
include g

lemma Charges.dips :
    plateQuote v.sta ⊤ (v.basin φ z e) A n i =
    gap ⊤ (Finset.univ.inf fun k => v.paid A e (φ k) z i) / v.sta.unit n i := by
  let f := changeBill h.tailor (h.plate.views e i) s (v.r i) (A i)
  have top : f.push ⊤ = ⊤ :=
    f.push_top.trans (Mor.epic_iff_range.mp (h.capital.validate _ g.sound g.valid g.plain).1)
  rw [v.quote]
  change gap ⊤ _ / _ = _
  erw [← top, Mor.gap_gc, basin,
    Finset.apply_inf_eq_inf_comp f.pull f.pull_inf f.pull_top]
  rfl


end Stay
omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Fintype M] in
lemma bouquet_dist {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    (u v : M → α) (L : Finset M) :
    rdist (L.inf u) (L.inf v) ≤ ∑ k ∈ L, rdist (u k) (v k) ∧
    rdist (L.sup u) (L.sup v) ≤ ∑ k ∈ L, rdist (u k) (v k) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert k L hk ih =>
    rw [Finset.inf_insert,Finset.inf_insert,Finset.sup_insert,Finset.sup_insert,
        Finset.sum_insert hk]
    constructor
    · exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans
        ((rdist_sup_add_rdist_inf ..).trans (add_le_add le_rfl ih.1))
    · exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans
        ((rdist_sup_add_rdist_inf ..).trans (add_le_add le_rfl ih.2))




lemma Permit.basin_quote [SprintKit] [PrintedKit] [Serre.Available.{0}]
    {D : Daylight S} {c : Census} (P : Permit D c h)
    {φ : M → Fleck (fun i => (v.T i).venue) j} {a z : ℚ} {e : I → ℝ} {b' : ℕ} {x : Qty}
    (morn : ∀ k, Morning D U v.T v.g (φ k) a)
    (live : XP.Live v.g a x z) (pos : 0 < z)
    (ww : ∀ᶠ i in U.f, 1 ≤ e i)
    (t : Tier v.d v.g b' x A n) :
    Tendsto (fun i => plateQuote v.sta ⊤ (v.basin φ z e) A n i -
      juice m v.T φ z e i (v.letters A i)) U.f (𝓝 0) := by
  have errors := tendsto_finsetSum Finset.univ (fun k _ => P.paid (morn k) t live pos e)
  rw [Finset.sum_const_zero] at errors
  apply squeeze_zero_norm' _ errors
  filter_upwards [P.charges t,ww] with i g w
  rw [g.dips, ← g.bouquet _ _ _ (zero_lt_one.trans_le w), ← Finset.sum_div,
      ← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos g.fare_pos]
  apply div_le_div_of_nonneg_right _ g.fare_pos.le
  rw [gap,gap,top_inf_eq,top_inf_eq,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (abs_rk_sub_le_rdist ..).trans (bouquet_dist ..).1

end OAI.NumberTheory.Langlands.LatticeModifications.KH
