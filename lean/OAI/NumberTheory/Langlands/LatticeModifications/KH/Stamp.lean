module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Seal

/-!
# Tags at a sealed morning
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

namespace Stay

variable {j : ℕ} {v : Stay h.plate U y} {x : Qty} {A : I → Tokens}

omit [VelocityKit] [QLinear B.N] in
/-- extend year cuts to all sigil words. -/
lemma extend_labels (w : I → Sigils) (k : ∀ i, m.outpost.Cuts S (w i)) :
    ∃ q : ∀ (_ : I) u, m.outpost.Cuts S u, k = fun i => q i (w i) := by
  classical
  refine ⟨fun i u => if h : w i = u then h ▸ k i else ⊥, ?_⟩
  funext i
  simp

lemma wax_actual {φ : Fleck (fun i => (v.T i).venue) j} {z : ℝ} (k : v.labels) :
    WaxYears v.d v.T φ z (fun i => k i (v.actualWord A i)) ↔
      WaxYears v.d v.T φ z (v.unfoldYear k A) := by
  have agree : ∀ᶠ i in U.f, v.actualWord A i = v.letters A i := v.word_marker
  apply eventually_congr
  filter_upwards [v.d.epoch.eventually_iff.mp agree] with i ai
  apply forall_congr'
  intro n
  apply eventually_congr
  filter_upwards [ai] with j hj
  rw [hj]

end Stay


variable {j : ℕ} {v : Stay h.plate U y} {x : Qty} {A : I → Tokens} {n : I → Marker}

namespace Stay

variable (v) (e : I → ℝ) (A)

/-- preHigh at seal yaw. -/
abbrev paid (φ : Fleck (fun i => (v.T i).venue) j) (z : ℚ) (i : I) :=
  preHigh (o := m.outpost) (P := h.plate) (v.r i) (e i) (h.narrow e (waxSeal m v.T φ) i) z (A i)

/-- tag at actual. -/
abbrev tag (k : v.labels) (i : I) :=
  h.tag (v.r i) (e i) (A i) (k i (v.actualWord A i))

abbrev sign (φ : Fleck (fun i => (v.T i).venue) j) (z : ℚ) : v.labels :=
  fun i => waxSeal m v.T φ i z


namespace Charges

variable [PrintedKit] {v A} {φ : Fleck (fun i => (v.T i).venue) j}
  {z : ℚ} {i : I} (g : v.Charges A n i)
include g

lemma debt (p : 0 < z) :
    rdist (v.paid A e φ z i) (v.tag A e (v.sign φ z) i) / v.sta.unit n i ≤
      gap (v.sign φ z i (v.letters A i)) (v.plan i (v.letters A i)) /
        v.billUnit i (v.letters A i) := by
  rw [← g.agree, ← g.normalize]
  apply div_le_div_of_nonneg_right _ g.fare_pos.le
  have d := h.capital.high_debt (h.plate.views e i) (waxSeal m _ φ i)
    g.sound g.valid g.plain z
  erw [g.gem (by simp [p.ne'])] at d
  exact d

lemma law (k r : v.labels) :
    gap (v.tag A e k i) (v.tag A e r i) / v.sta.unit n i ≤
      gap (r i (v.letters A i)) (k i (v.letters A i)) /
        v.billUnit i (v.letters A i) := by
  rw [← g.agree, ← g.normalize]
  apply div_le_div_of_nonneg_right _ g.fare_pos.le
  exact h.capital.voucher_gap_le (h.plate.views e i) _ _ _

end Charges
end Stay


namespace Permit

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
    {φ : Fleck (fun i => (v.T i).venue) j} {a z : ℚ} {b' : ℕ}
    (P : Permit D c h)
    (morn : Morning D U v.T v.g φ a)
    (t : Tier v.d v.g b' x A n) (live : XP.Live v.g a x z) (pos : 0 < z)
include P morn t live pos

lemma sign :
    WaxYears v.d v.T φ z (v.unfoldYear (v.sign φ z) A) :=
  (P.seal_era morn v.valid (v.winter.mono v.sub) t.load live pos).1

/-- Any optimizers at era match. -/
lemma wax_dist (k : v.Panels A) (wk : WaxYears v.d v.T φ z k) :
    Tendsto (fun i =>
      rdist (v.sign φ z i (v.letters A i)) (k i) / v.billUnit i (v.letters A i)) U.f (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Stay.extend_labels _ k
  have w := P.sign morn t live pos
  have uv := Tendsto.add (P.soft_wax morn t.load live pos le_rfl _ k w wk)
    (P.soft_wax morn t.load live pos le_rfl k _ wk w)
  simpa only [add_zero, rdist, add_div] using uv

variable [SprintKit] [PrintedKit] (e : I → ℝ)

lemma paid :
    Tendsto (fun i => rdist (v.paid A e φ z i) (v.tag A e (v.sign φ z) i) /
      v.sta.unit n i) U.f (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (P.soft_plan morn t.load live pos _ (P.sign morn t live pos))
  · filter_upwards [P.charges t] with i g using div_nonneg (rdist_nonneg ..) g.fare_pos.le
  · filter_upwards [P.charges t] with i g using g.debt e pos



lemma pre (k : ∀ i, m.outpost.Cuts S (v.actualWord A i)) (wk : WaxYears v.d v.T φ z k) :
    Tendsto (fun i => rdist (v.paid A e φ z i) (h.tag (v.r i) (e i) (A i) (k i)) /
      v.sta.unit n i) U.f (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Stay.extend_labels _ k
  have tend := (P.paid morn t live pos e).add
    (P.wax_dist morn t live pos _ ((Stay.wax_actual k).mp wk))
  rw [add_zero] at tend
  apply squeeze_zero' ?_ ?_ tend
  · filter_upwards [P.charges t] with i g using div_nonneg (rdist_nonneg ..) g.fare_pos.le
  · filter_upwards [P.charges t] with i g
    apply le_trans (div_le_div_of_nonneg_right
      (rdist_triangle _ (v.tag A e (v.sign φ z) i) _) g.fare_pos.le)
    rw [add_div]
    apply add_le_add le_rfl
    rw [rdist_comm, rdist, rdist, add_div, add_div]
    exact add_le_add (g.law e k _) (g.law e _ k)

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.KH

