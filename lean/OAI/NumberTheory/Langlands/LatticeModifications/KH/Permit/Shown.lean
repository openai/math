module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ledger

/-!
# Shown ledger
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

namespace Permit

variable [SprintKit] [Serre.Available.{0}]
  {D : Daylight S} {c : Census} (P : Permit D c h)
include P

variable {v : Stay h.plate U y} {x : Qty} {z : ℚ}
    {a b' : I → Ribbon m.outpost S}
    {A : I → Tokens} {n : I → Marker}

lemma shown_iff :
    Shown h U v.g v.r x a z ↔
      (z = 0 → ∀ i w, a i 0 w = ⊥) ∧
      ∀ {A n}, OrdMark v.sta x A n →
        v.Soft (v.gem a z A) (v.unfoldYear v.plan A) := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro A
  apply forall_congr'
  intro n
  apply forall_congr'
  intro t
  apply tendsto_congr'
  filter_upwards [P.charges (v.tier t)] with i g
  erw [g.normalize, g.agree]
  rw [show wordAt (v.r i) (A i) = _ from g.agree]


lemma shows {H' : Legend.Patch l} {y' R} {site : Site R}
    (vest : Vested D H' v.d v.T v.f v.g y' site a)
    (live : XP.Live v.g y' x z) :
    Shown h U v.g v.r x a z := by
  obtain ⟨_,_,_,holds,lt,f⟩ := vest
  have k : Canton D H' v _ site a _ _ := ⟨f,holds⟩
  exact (P.shown_iff (v := v)).mpr ⟨fun _ => k.zero,fun t =>
    k.attends P ⟨live.white,live.nonneg,live.le.trans (mul_le_mul_of_nonneg_right lt.le
      (Finset.sum_nonneg fun _ _ => live.white.nonneg _))⟩ ((v.tier t).drop (by decide))⟩

lemma shown_bot (v : Stay h.plate U y) :
    Shown h U v.g v.r x ⊥ z := by
  apply (P.shown_iff (v := v)).mpr
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro _ _ _
  simp [Stay.Soft,Stay.gem,gap]

lemma shown_sup (v : Stay h.plate U y)
    (u : Shown h U v.g v.r x a z) (t : Shown h U v.g v.r x b' z) :
    Shown h U v.g v.r x (a ⊔ b') z := by
  rw [P.shown_iff (v := v)] at *
  refine ⟨fun h i w => by simp [u.1 h,t.1 h], ?_⟩
  intro A n mark
  let l := v.gem a z A
  let r := v.gem b' z A
  classical
  have soft := Stay.Soft.sup (f := fun i : Bool => if i then l else r)
    (fun | true => u.2 mark | false => t.2 mark) {true, false}
  simpa using! soft


variable [PrintedKit]

lemma shown_pre (u : Shown h U v.g v.r x a z)
    (t : OrdMark v.sta x A n) (W : ℝ) :
    Tendsto (fun i =>
      rdist (preHigh (o := m.outpost) (P := h.plate) (v.r i) W
        (h.narrow (fun _ => W) a i) z (A i))
        (h.tag (v.r i) W (A i) (a i z _)) / v.sta.unit n i) U.f (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (u.2 t)
  · filter_upwards [P.charges (v.tier t)] with i g using div_nonneg (rdist_nonneg ..) g.fare_pos.le
  · filter_upwards [P.charges (v.tier t)] with i g
    apply div_le_div_of_nonneg_right _ g.fare_pos.le
    have e := h.capital.high_debt (Cloud.normalize W) (a i) g.sound g.valid g.plain z
    erw [g.gem (fun h => u.1 h i)] at e
    exact e

lemma shown_price (u : Shown h U v.g v.r x a z)
    (t : OrdMark v.sta x A n) (W : ℝ) :
    Tendsto (fun i =>
      plateQuote v.sta ⊤ (plateAt h v.r W a z) A n i -
        rk (a i z (v.letters A i)) / v.scale A i) U.f (𝓝 0) := by
  rw [P.shown_iff (v := v)] at u
  apply squeeze_zero_norm' _ (u.2 t)
  filter_upwards [P.charges (v.tier t)] with i g
  rw [Real.norm_eq_abs]
  exact g.fare_compare _ (fun h => u.1 h i)


lemma shown_empty (v : Stay h.plate U y) (W : ℝ) :
    OrdLE v.sta x ⊤ (plateAt h v.r W ⊥ z) := by
  intro A n t
  have L := P.shown_price (P.shown_bot (z := z) v) t W
  simpa using! L

omit [SprintKit] [Serre.Available] P in
private lemma anti (u : Shown h U v.g v.r x a z)
    (u' : Shown h U v.g v.r x b' z)
    {i : I} (g : v.Charges A n i) (le : b' ≤ a) (W : ℝ) :
    plateAt h v.r W a z i (A i) ≤ plateAt h v.r W b' z i (A i) := by
  have h := g.compare (fun _ => W) (fun h => u.1 h i) (fun h => u'.1 h i)
  rw [gap_eq_zero.mpr (le _ _ _),zero_div,v.quote,
    div_le_iff₀ g.fare_pos,zero_mul] at h
  exact gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

omit [SprintKit] [Serre.Available] P [PrintedKit]
     [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private lemma inf_fare {α : Type*} [Lattice α] [OrderTop α] [Ranked α]
    {p q j : α} (le : j ≤ p ⊓ q) (d : ℝ) {P Q J : ℝ} (sub : J ≤ P + Q) :
    gap (p ⊓ q) j / d ≤
      gap ⊤ (p ⊔ q) / d + ((gap ⊤ j / d - J) - ((gap ⊤ p / d - P) + (gap ⊤ q / d - Q))) := by
  have mod := rk_sup_add_rk_inf p q
  simp only [gap, inf_eq_right.mpr le,top_inf_eq]
  rw [show rk (p ⊓ q) = _ from eq_sub_of_add_eq' mod]
  linear_combination sub


lemma shown_joint (v : Stay h.plate U y)
    (u : Shown h U v.g v.r x a z) (r : Shown h U v.g v.r x b' z) (W : ℝ) :
    let p := plateAt h v.r W a z
    let q := plateAt h v.r W b' z
    let j := plateAt h v.r W (a ⊔ b') z
    OrdLE v.sta x ⊤ (p ⊔ q) → OrdLE v.sta x (p ⊓ q) j ∧ OrdLE v.sta x j (p ⊓ q) := by
  intro p q j bu
  have s := P.shown_sup v u r
  have le {A n i} (g : v.Charges A n i) : j i (A i) ≤ (p ⊓ q) i (A i) :=
    le_inf (anti s u g le_sup_left W) (anti s r g le_sup_right W)
  constructor <;> intro A n t
  · have zero : Tendsto (plateQuote v.sta ⊤ (p ⊔ q) A n) U.f (𝓝 0) := bu A n t
    have bound := zero.add
      ((P.shown_price s t W).sub ((P.shown_price u t W).add (P.shown_price r t W)))
    rw [add_zero,sub_zero,add_zero] at bound
    change Tendsto (plateQuote v.sta (p ⊓ q) j A n) _ _
    apply squeeze_zero' ?_ ?_ bound
    · filter_upwards [P.charges (v.tier t)] with i g
      rw [v.quote]
      exact div_nonneg (gap_nonneg ..) g.fare_pos.le
    · filter_upwards [P.charges (v.tier t)] with i g
      simp only [v.quote]
      apply inf_fare (le g)

      rw [← add_div, ← rk_sup_add_rk_inf]
      exact div_le_div_of_nonneg_right
        (le_add_of_nonneg_right ((len _).nonneg _)) (v.scale_pos ..).le
  · change Tendsto (plateQuote v.sta j (p ⊓ q) A n) _ _
    apply tendsto_const_nhds.congr'
    filter_upwards [P.charges (v.tier t)] with i g
    rw [v.quote, gap_eq_zero.mpr (le g), zero_div]

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.KH
