module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.WaxEra
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Salary
import OAI.Combinatorics.Langlands.GapSup

/-!
# KH ledger for a tier

Fuse wax cuts. Gives price and orientation of high plates at a stay,
and their agreement with coupons. Width not required positive here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open Combinatorics.Langlands
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable [Serre.Available.{0}] {D : Daylight S}
    {v : Stay h.plate U y}
    {H' : Legend.Patch l} {j : ℕ}
    {R : Province l} {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
variable {x : Qty} {z : ℚ} {A : I → Tokens}

namespace Stay
abbrev gem (v : Stay h.plate U y) (r : I → Ribbon m.outpost S) (z : ℚ) (A) :
    v.Panels A := fun i => r i z (v.letters A i)

namespace Soft
variable {u t w : v.Panels A}
omit [Serre.Available] in
lemma mono_right (k : v.Soft u t) (e : ∀ᶠ i in U.f, t i ≤ w i) : v.Soft u w :=
  squeeze_zero' (.of_forall fun _ => div_nonneg (gap_nonneg ..) (v.scale_pos ..).le)
    (e.mono fun _ le => div_le_div_of_nonneg_right
      (gap_anti_right le _) (v.scale_pos ..).le) k

omit [Serre.Available] in
lemma sup {M : Type} {f : M → v.Panels A} (c : ∀ m, v.Soft (f m) w) (s : Finset M) :
    v.Soft (fun i => s.sup (fun m => f m i)) w := by
  have a := tendsto_finsetSum s (fun m _ => c m)
  simp only [Finset.sum_const_zero, ← Finset.sum_div] at a
  exact squeeze_zero (fun _ => div_nonneg (gap_nonneg ..) (v.scale_pos ..).le)
    (fun _ => div_le_div_of_nonneg_right (gap_sup_left ..) (v.scale_pos ..).le) a

end Soft
end Stay


namespace Secured
variable {M : Type} {φ : M → Fleck (fun i => (v.T i).venue) j}
    {k : M → I → Ribbon m.outpost S}

lemma earn (s : Secured site v.d v.T v.g j a r φ k z (v.letters A))
    (w : v.Panels A) (c : ∀ m, v.Soft (v.gem (k m) z A) w) :
    v.Soft (v.gem r z A) w := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨t,d⟩ := s.dense _ (half_pos he)
  have a : ∀ᶠ i in U.f, gap (t.sup (fun m => v.gem (k m) z A i)) (w i) / v.scale A i < ε/2 :=
    (Stay.Soft.sup c t).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [a, d] with i a d
  have p := v.scale_pos A i
  rw [Real.dist_eq,sub_zero, abs_of_nonneg (div_nonneg (gap_nonneg ..) p.le), div_lt_iff₀ p]
  exact (gap_triangle ..).trans_lt ((add_lt_add_of_le_of_lt d ((div_lt_iff₀ p).mp a)).trans_eq
    (show ε/2 * v.scale A i + _ = _ by rw [← add_mul,add_halves]))

end Secured

namespace Canton
variable {standard : Bool}

variable (g : Canton D H' v j site r n a standard)
include g

lemma yaw_zero (w : v.Panels A) : v.Soft (v.gem r 0 A) w := by
  simp only [Stay.Soft,Stay.gem,g.zero,gap_bot_left,zero_div]
  exact tendsto_const_nhds


variable {c : Census} (e : Permit D c h)
    {t : I → Marker} (w : XP.Live v.g a x z)
    (q : Tier v.d v.g n x A t)
include e w q

lemma attends : v.Soft (v.gem r z A) (v.unfoldYear v.plan A) := by
  rcases w.nonneg.eq_or_lt with hl|hl
  · subst z; exact g.yaw_zero _
  obtain ⟨_,_,k,s⟩ := g.secured
  have u := s.secures w hl q
  exact u.earn _ fun m =>
    e.soft_plan (s.morn m) q.load w hl (fun i => k m i z) (u.wax m)

lemma ahead {z'} (w' : XP.Live v.g a x z') (le : z ≤ z') :
    v.Soft (v.gem r z A) (v.gem r z' A) := by
  rcases w.nonneg.eq_or_lt with hl|hl
  · subst z; exact g.yaw_zero _
  obtain ⟨_,_,k,s⟩ := g.secured
  have u := s.secures w hl q
  have u' := s.secures w' (hl.trans_le le) q
  exact u.earn _ fun m =>
    (e.soft_wax (s.morn m) q.load w hl le
      (fun i => k m i z) (fun i => k m i z') (u.wax m) (u'.wax m)).mono_right
        (u'.includes m)

variable [SprintKit] [PrintedKit]

lemma fee (W : I → ℝ) :
    Tendsto (plateQuote v.sta ⊤ (v.brow W r z) A t)
      U.f (𝓝 (site.fare v.g v.t x z)) := by
  apply by_difference (g.rank w q)
  apply squeeze_zero_norm' _ (g.attends e w q)
  filter_upwards [e.charges q] with i hi
  rw [Real.norm_eq_abs]
  exact hi.fare_compare W (fun _ => g.zero i)


lemma brow_anti {z'} (w' : XP.Live v.g a x z') (le : z ≤ z') (W : I → ℝ) :
    Tendsto (plateQuote v.sta (v.brow W r z') (v.brow W r z) A t) U.f (𝓝 0) := by
  apply squeeze_zero' _ _ (g.ahead e w q w' le)
  · filter_upwards [e.charges q] with i hi
    rw [v.quote]
    exact div_nonneg (gap_nonneg ..) hi.fare_pos.le
  · filter_upwards [e.charges q] with i hi
    exact hi.compare W (fun _ => g.zero i) (fun _ => g.zero i)

end Canton

namespace Stay

abbrev coupon (v : Stay h.plate U y) (W : I → ℝ) (r : I → Ribbon m.outpost S) (z : ℚ) :=
  (v.award r).plate (v.lamps W) z

variable [PrintedKit]

omit [Serre.Available] in
lemma alike (W : I → ℝ) (q : Load v.d v.g x A) :
    ∀ᶠ i in U.f, v.brow W r z i (A i) = v.coupon W r z i (A i) := by
  filter_upwards [q.allowed.valid,q.plain,v.sound,v.kit] with i valid plain sound kit
  rw [← kit] at valid
  exact h.capital.high_award (h.plate.views W i) (r i) sound valid plain z

end Stay


namespace Canton
variable {standard : Bool}
variable [PrintedKit] [SprintKit]
    (g : Canton D H' v j site r n a standard)
    {c : Census} (e : Permit D c h)
    {t : I → Marker} (w : XP.Live v.g a x z)
    (q : Tier v.d v.g n x A t) (W : I → ℝ)
include g e w q

lemma coupon_anti {z'} (w' : XP.Live v.g a x z') (le : z ≤ z') :
    Tendsto (plateQuote v.sta (v.coupon W r z') (v.coupon W r z) A t) U.f (𝓝 0) := by
  apply (g.brow_anti e w q w' le W).congr'
  filter_upwards [Stay.alike (r := r) (z := z) W q.load, Stay.alike (r := r) (z := z') W q.load]
    with i a b
  rw [v.quote,v.quote, a,b]

lemma price :
    Tendsto (fun i => rk (v.coupon W r z i (A i)) / v.sta.unit t i)
      U.f (𝓝 (v.rate site x z)) := by
  apply ((e.gross g.holds.honest q W).sub (g.fee e w q W)).congr'
  filter_upwards [Stay.alike (r := r) (z := z) W q.load] with i hi
  rw [v.quote,v.quote, ← sub_div, hi]
  congr 1
  change gap ⊤ ⊥ - gap ⊤ _ = _
  simp [gap,Sb.rk_bot]

end Canton
end OAI.NumberTheory.Langlands.LatticeModifications.KH
