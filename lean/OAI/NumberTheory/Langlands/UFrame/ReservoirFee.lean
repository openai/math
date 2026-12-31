module

import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.UFrame.ReservoirGrowth
public import OAI.NumberTheory.Langlands.PriceTariff
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Gauge fees detect effective objects and short covers

Here the coefficient enlargement can be any priced category with
the tank as heart (price units = fractions of fixed width), and we need only the *criterion* of coming from
effective modules (later, the essential image of a functor).
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open _root_.CategoryTheory Depths Win
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {P : I → Cloud} {w : ℝ}
  {D : TriCat.{0}} {Q : Price D} {p : ℝ}

/-- A fee at depth d, modeled on cone cost of the period of that depth. -/
structure GaugeFee (u : AF (U.tank P w).cat (Q.heart p)) (d : ℝ) (φ : D → ℝ) : Prop
    extends Q.Fee φ where
  value (M) : φ (u M).1 = 2 * U.gauge P M d / w

/-- A cheap fee is attainable at each depth (positive). For flexibility
this may depend on the object — we needn't prove this predicate sealed. -/
def Cool (u : AF (U.tank P w).cat (Q.heart p)) (c : ℝ) (X : D) : Prop :=
  ∀ d, 0 < d → ∃ φ, GaugeFee u d φ ∧ φ X ≤ c * d

/-- A full cost fee exists at this depth. -/
def Hot (u : AF (U.tank P w).cat (Q.heart p)) (d : ℝ) (X : D) : Prop :=
  ∃ φ, GaugeFee u d φ ∧ φ X = 2 * Q.mass X

variable {u : AF (U.tank P w).cat (Q.heart p)} {c d : ℝ} {X Y : D}

lemma Cool.iso (h : Cool u c X) (e : X ≅ Y) : Cool u c Y := by
  intro d hd
  obtain ⟨φ, f, l⟩ := h d hd
  exact ⟨φ, f, (f.iso e).ge.trans l⟩

lemma Hot.iso (h : Hot u d X) (e : X ≅ Y) : Hot u d Y := by
  obtain ⟨φ, f, l⟩ := h
  exact ⟨φ, f, by rw [← f.iso e, l, Q.mass_iso e]⟩

variable [Brew]

lemma gauge_le (M : (U.tank P w).cat) (d : ℝ) : U.gauge P M d ≤ len _ M :=
  le_of_tendsto_of_tendsto' (U.tendsto_gauge P M d) (U.ranked_transfers _ M)
    (fun i ↦ (len _).h_le (incl (M.rep i)) d)

lemma GaugeFee.bound {φ : D → ℝ} (g : GaugeFee u d φ) (hw : 0 < w) (hs : u.EssSurj)
    (hm : ∀ M, Q.mass (u M).1 = len _ M / w) :
    ∀ X, φ X ≤ 2 * Q.mass X := by
  apply g.tariff.bound p
  intro Z
  obtain ⟨M, ⟨e⟩⟩ := hs Z
  rw [← g.iso e.unheart, ← Q.mass_iso e.unheart, g.value, hm]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  exact mul_le_mul_of_nonneg_left (gauge_le M _) (by norm_num)

/-- Any cheap object comes from effective modules by stable operations. -/
theorem Cool.control [U.CI] (h : Cool u c X) (hw : 0 < w) (hs : u.EssSurj)
    {R : D → Prop} (r : D.Stable R) (b : ∀ M, R (u (U.pump P w M)).1) :
    R X := by
  have g (d : Set.Ioi (0 : ℝ)) := h d d.2
  choose φ fee le using g
  have t := Price.sealed_control (fun d ↦ (fee d).toFee) Subtype.val
  refine t.le r p ?_ X ⟨c, le⟩
  rintro Y hy ⟨a, ha⟩
  obtain ⟨M, ⟨e⟩⟩ := hs ⟨Y, hy⟩
  have bp : ∃ m, Nonempty (IsoA (U.pump P w m) M) := by
    rw [U.pumped_iff]
    refine ⟨a*w/2, fun d hd ↦ ?_⟩
    have e' : (u M).1 ≅ Y := e.unheart
    have l := ha ⟨d, hd⟩
    rw [← (fee _).iso e', (fee _).value] at l
    change 2 * U.gauge P M d / w ≤ a * d at l
    rw [div_le_iff₀ hw] at l
    linarith
  obtain ⟨m, ⟨i⟩⟩ := bp
  exact r.via_iso (((u.iso i).trans e).unheart) (b m)

lemma Cool.piece_profile (h : Cool u c X) (hw : 0 < w) {x y : ℝ} (M)
    (e : (u (U.pump P w M)).1 ≅ Q.piece x y X) :
    (len _).profile (incl M) 0 ≤ c*w/2 := by
  have := (U.brew P).W.depthBounded
  rw [Length.profile_zero_le_iff]
  intro t
  obtain ht|ht := le_or_gt t 0
  · rw [Length.h_nonpos _ ht, max_eq_right ht, zero_mul]
  rw [max_eq_left ht.le]
  obtain ⟨φ, f, l⟩ := h t ht
  have j := (f.piece X x y).trans l
  rw [← f.iso e, f.value, U.gauge_pump] at j
  rw [div_le_iff₀ hw] at j
  linarith

lemma Hot.piece_killed (h : Hot u d X) (hw : 0 < w) (hs : u.EssSurj)
    (hm : ∀ M, Q.mass (u M).1 = len _ M / w) {x y : ℝ} (M)
    (e : (u (U.pump P w M)).1 ≅ Q.piece x y X) :
    Killed d (incl M) := by
  obtain ⟨φ, f, l⟩ := h
  have j := f.tariff.piece_eq (f.bound hw hs hm) l x y
  rw [← f.iso e, ← Q.mass_iso e, hm, f.value, U.gauge_pump, U.pump_len] at j
  rw [← mul_div_assoc, div_left_inj' hw.ne'] at j
  change 2 * _ = 2 * len _ (incl M) at j
  apply (len_faithful _).sb_eq_zero.mp
  linarith [(len _).sb_D_add_h (incl M) d]

end OAI.NumberTheory.Langlands.UFrame
