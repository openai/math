module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ignite.RunwaySponsor
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.Audit.ClipSplice
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.SponsorNarrow
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler

/-!
# Tranches from KH wages

A pair of sites over the same province and their splice share VP
audits; on these audits they have splitting KH columns to positive
depth. Watch that depth with narrow lamps, then pass to the target
lamps using full-column spends monotonicity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open scoped Ac
open Filter
open scoped _root_.Topology
open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Clip
open Emission Lander

namespace Ignite

private lemma advance {g : Face} {j : ℕ} (slots : g.slots = {j}) {d : ℝ} (hd : 0 < d)
    {x a a' z} (l : XP.Live g a x z) (h : a < a') :
    ∃ w, XP.Live g a' x w ∧ z < w ∧ (w - (z : ℝ)) * d ≤ 1 := by
  obtain ⟨i, hi⟩ := l.white.positive j (by simp [slots])
  have in_g : (j, i) ∈ g := by
    by_contra ne
    exact hi.ne' (l.white.supports _ ne)
  have pos := Finset.sum_pos' (fun i _ => l.white.nonneg i) ⟨_, in_g, hi⟩
  obtain ⟨δ, p, e, b⟩ := delta hd (sub_pos.mpr (show z < XP.cap g a' x from
    l.le.trans_lt (mul_lt_mul_of_pos_right h pos)))
  refine ⟨z + δ, ⟨l.white, add_nonneg l.nonneg p.le, ?_⟩, lt_add_of_pos_right _ p, ?_⟩
  · exact (lt_sub_iff_add_lt'.mp e).le
  · simpa using b

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

variable [Serre.Available.{0}]
variable {D : Daylight S} {c : Census} {v : Stay h.plate U y} {j : ℕ} {R : Province l}
  {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}

theorem stages (pr : Permit D c h) (po : Post D (c.emblem l) h)
    (v : Stay h.plate U y) (slots : v.g.slots = {j})
    (paid : Vested D (c.emblem l) v.d v.T v.f v.g a site r) :
    ∃ a' > a, Stage D c v j site r 3 a' := by
  obtain ⟨_, j', a', holds, lt, hr⟩ := paid
  have eq := Finset.singleton_injective (slots.symm.trans hr.slots)
  subst j'
  have co : Canton D (c.emblem l) v j site r 3 a' := ⟨hr,holds⟩
  exact ⟨_,lt,pr,co,po co⟩

variable {x : Qty} {z : ℚ} {A : I → Tokens} {t : I → Marker}
  {W : I → ℝ} (large : ∀ᶠ i in U.f, 1 ≤ W i)
include large

private lemma Stage.alike (f : Stage D c v j site r 3 a)
    (hz : XP.Live v.g a x z) (mark : OrdMark (v.test 3 3) x A t) :
    ∀ᶠ i in U.f, v.brow W r z i (A i) = ((v.award r).plate (v.lamps W) z) i (A i) :=
  (f.salary.target zero_lt_one large le_rfl f.canton.pos le_rfl).alike hz mark

variable [Custodian.PrintingKit] [Custodian.LooseKit]
variable {a₁ a₂ a₃ : ℚ} {s₁ s₂ s₃ : Site R} {r₁ r₂ r₃ : I → Ribbon m.outpost S}

private lemma cover
    (f₁ : Stage D c v j s₁ r₁ 3 a₁)
    (f₂ : Stage D c v j s₂ r₂ 3 a₂)
    (f₃ : Stage D c v j s₃ r₃ 3 a₃)
    (e : a < min a₁ (min a₂ a₃))
    (s : Splice s₁ s₂ s₃) (hz : XP.Live v.g a x z)
    (mark : OrdMark (v.test 3 3) x A t) :
    Tendsto (fun i => gap ⊤ (v.brow W r₁ z i (A i) ⊔ v.brow W r₂ z i (A i)) / v.sta.unit t i)
      U.f (𝓝 0) := by
  obtain ⟨g, _⟩ := scouting v zero_lt_one
  obtain ⟨w, hw, lt, le⟩ := advance f₁.canton.slots f₃.positive hz e
  let d := (w - (z : ℝ)) * s₃.D
  have pos : 0 < d := mul_pos (sub_pos.mpr (Rat.cast_lt.mpr lt)) f₃.positive
  -- splice VP cuts just above z
  have e₁ : min a₁ (min a₂ a₃) ≤ a₁ := min_le_left ..
  have e₂ : min a₁ (min a₂ a₃) ≤ a₂ := min_le_of_right_le (min_le_left ..)
  have e₃ : min a₁ (min a₂ a₃) ≤ a₃ := min_le_of_right_le (min_le_right ..)
  have c₁ := f₁.ray g mark e₁
  have c₂ := f₂.ray g mark e₂
  rw [s.da] at c₁
  rw [s.db] at c₂
  have fee_le : fee s₃ w ≤ fee s₁ w ⊔ fee s₂ w := by
    intro i
    change (w : ℝ) * s₃.e i ≤ max ((w : ℝ) * s₁.e i) ((w : ℝ) * s₂.e i)
    rw [← s.fee]
    change _ * max _ _ ≤ _
    rcases le_total (s₁.e i) (s₂.e i) with h | h
    · rw [max_eq_right h]
      exact le_max_right ..
    · rw [max_eq_left h]
      exact le_max_left ..
  have vp := Audit.splice c₁ c₂ (f₃.ray g mark e₃) (congrFun s.pay _)
    (hz.larger e.le) hw lt fee_le
  -- watch depth d, then pass to W: split narrow columns
  have split := (f₁.watches g mark d pos).split (m := v.lamps W) pos vp
    (large.mono fun i wi => Scope.spends h pos (le.trans wi))
  -- identify the KH columns
  refine split.congr' ?_
  filter_upwards [f₁.alike large (hz.larger (e.le.trans e₁)) mark,
    f₂.alike large (hz.larger (e.le.trans e₂)) mark] with i h₁ h₂
  rw [h₁,h₂]
  rfl

variable [SprintKit] [PrintedKit] [Paycheck.PaycheckKit]

theorem tranche (v : Stay h.plate U y) (peel : XP.Peeling)
    (pr : Permit D c h) (po : Post D (c.emblem l) h) :
    Tranche (o := m.outpost) D (c.emblem l) v.d v.T v.t v.f v.g v.r (h.narrow W) := by
  obtain ⟨j, hj⟩ := v.unary
  have brill {a R} {site : Site R} {r} (h : Vested (o := m.outpost) D (c.emblem l)
      v.d v.T v.f v.g a site r) :=
    let ⟨_, e, f⟩ := stages pr po v hj h
    f.brill large peel h.1 e
  refine ⟨brill, pr.quoin v W, ?_⟩
  intro a R s₁ s₂ s₃ r₁ r₂ r₃ x z ha hb hc s hz i j
  obtain ⟨_, e₁, f₁⟩ := stages pr po v hj ha
  obtain ⟨_, e₂, f₂⟩ := stages pr po v hj hb
  obtain ⟨_, e₃, f₃⟩ := stages pr po v hj hc
  exact Clip.cloven (f₁.salary.target zero_lt_one large le_rfl ha.1 e₁.le).narrow
    (brill ha) (brill hb) (brill hc) hz (congrFun (congrFun s.pay.symm _) _)
    (pr.quoin v W i) (pr.quoin v W j)
    (fun _ _ mark => cover large f₁ f₂ f₃ (lt_min e₁ (lt_min e₂ e₃)) s hz (earlier mark))

end Ignite
end OAI.NumberTheory.Langlands.LatticeModifications.KH
