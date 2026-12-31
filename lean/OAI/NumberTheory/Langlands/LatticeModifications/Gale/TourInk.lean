module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPoster
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourFare
import OAI.NumberTheory.Langlands.Fr.RibbonBasic
import OAI.NumberTheory.Langlands.Fr.Span

/-!
# Making pass presentations

A uniform list of bells with analytic pickups (allowing clearance within cap)
yields an analytic presentation of the warmed mixing module. The bells'
hot and cold prices cancel: total offset is constant.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Period Filter Matrix _root_.Topology
open scoped AlgebraicGeometry.Langlands.Berk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "V" => ι → FrameC p
local notation "Mod" => Submodule (AinfC p) (ι → FrameC p)

/-- A uniform list. -/
def Tape {D α : Type} (P : (D → α) → Prop) (l : D → List α) :=
  ∃ k : List (D → α), (∀ z, l z = k.map fun x => x z) ∧ ∀ x ∈ k, P x

def Shine (X : Sheet p) (x : X.Pt → Fr p ι) :=
  ∃ y, X.Bright y ∧ ∀ z, deck (x z) = deck (y z)

namespace Bell

structure Ringing (X : Sheet p) (x : X.Pt → Bell p ι) : Prop where
  center (z w) : (x z).center = (x w).center
  pick (z w b) : ((x z).ear b).cell.pick = ((x w).ear b).cell.pick
  balanced (z) : ((x z).ear true).price + ((x z).ear false).price = 0
  reads (b : Bool) : ∃ c : ℝ, ∃ v : ι → X.Pt → (V), (∀ i, X.Ray (v i)) ∧
    0 ≤ c ∧ ∀ z, c ≤ (x z).cap ∧ ((x z).ear b).Reads c (fun i => v i z)

open Pass

variable {X : Sheet p} {x : X.Pt → Bell p.val ι}

lemma Ringing.tick (r : Ringing X x) (z w : X.Pt) :
    (x z).tick true live + (x z).tick false live =
      (x w).tick true live + (x w).tick false live := by
  rw [tick_live, tick_live, tick_live, tick_live,
    add_add_add_comm, r.balanced, add_zero,
    add_add_add_comm ((x w).bare true), r.balanced, add_zero]
  simp [bare, bias, r.pick z w, r.center z w]

lemma Ringing.bulbs (r : Ringing X x) {h l} (ha : ∀ z, (x z).Air h l) (b) :
    ∃ s : List (Bulb X ι), (∀ a ∈ s, a.Lit (h + h)) ∧
      ∀ z, ∀ D ≥ h + h, ∀ M : Mod,
        lag (edge D (fun _ => false) (b, x z)) (deck (cell (b, x z)).lower) ≤ M →
        ((cell (b, x z)).paint (weight D live (b, x z)) ≤ M ↔
          ∀ a ∈ s, a.paint D z ≤ M) := by
  rcases isEmpty_or_nonempty X.Pt with g | ⟨⟨w⟩⟩
  · exact ⟨[], by simp, fun z => isEmptyElim z⟩
  obtain ⟨c, v, hv, hc, g⟩ := r.reads b
  let d (z : X.Pt) (D : ℝ) := offset D b + (x z).bias b
  let bulb (i) : Bulb X ι := ⟨v i, fun D => d w D - c⟩
  have bound z D (hd : h + h ≤ D) : (x z).cap ≤ d z D ∧ d z D ≤ D := by
    cases b <;> simp [d, bias, offset] <;> constructor <;>
      linarith only [hd, (ha z).cap, (ha z).lower, (ha z).upper]
  refine ⟨(((x w).ear b).cell.pick.toList.map bulb), ?_, ?_⟩
  · rw [List.forall_mem_map]
    intro i _
    refine ⟨hv i, ?_, ?_⟩
    · change Continuous (fun D => d w D - c)
      cases b <;> simp only [d, offset, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    · intro D hd
      have e := bound w D hd
      exact ⟨sub_nonneg.mpr ((g w).1.trans e.1), (sub_le_self _ hc).trans e.2⟩
  · intro z D hd M hm
    have ed : edge D (fun _ => false) (b, x z) = d z D - (x z).cap := by
      simp [edge, low, d, add_sub_assoc]
    rw [ed] at hm
    have hk i : d z D - (x z).cap ≤ d z D + ((x z).ear b).q i := by
      linarith only [(ha z).cap, (abs_le.mp ((ha z).q b i)).1]
    have t := (g z).2.switch (d z D) (sub_nonneg.mpr (bound z D hd).1)
      (fun i _ => hk i) (by gcongr; exact (g z).1) hm
    have wt : weight D live (b, x z) = fun i => d z D + ((x z).ear b).q i := by
      funext; simp [weight, live, d, add_assoc]
    rw [cell, wt, ←sup_eq_right, t, sup_eq_right, ink]
    simp only [iSup_le_iff, List.forall_mem_map, Finset.mem_toList, d, bulb, Bulb.paint,
      bias, r.center z w, r.pick z w]

end Bell

lemma Shine.bulbs {X : Sheet p} {x : X.Pt → Fr p ι} (h : Shine X x) (B : ℝ) (hB : 0 ≤ B) :
    ∃ s : List (Bulb X ι), (∀ a ∈ s, a.Lit B) ∧
      ∀ z D (M : Mod), (deck (x z) ≤ M ↔ ∀ a ∈ s, a.paint D z ≤ M) := by
  obtain ⟨y, hy, e⟩ := h
  let bulb (i) : Bulb X ι := ⟨fun z => (y z).val.col i, fun _ => 0⟩
  refine ⟨Finset.univ.toList.map bulb, ?_, ?_⟩
  · rw [List.forall_mem_map]
    exact fun i _ => ⟨hy.ray i, continuous_const, fun hb => ⟨le_rfl, hB.trans hb⟩⟩
  · intro z D M
    rw [e, deck_le, List.forall_mem_map]
    simp [bulb, Bulb.paint, Submodule.span_singleton_le_iff_mem]

namespace Pass

structure Ringing (X : Sheet p) (r : X.Pt → Pass p ι) : Prop where
  first : Shine X fun z => (r z).first
  last : Shine X fun z => (r z).last
  bells : Tape (Bell.Ringing X) fun z => (r z).bells

variable {X : Sheet p} {r : X.Pt → Pass p.val ι}

lemma Ringing.sound (g : Ringing X r) (z w : X.Pt) :
    (r z).sound true live + (r z).sound false live =
      (r w).sound true live + (r w).sound false live := by
  obtain ⟨k, e, h⟩ := g.bells
  simp only at e
  unfold Pass.sound
  rw [← tally.add, ← tally.add, e z, e w, tally.map, tally.map]
  exact tally.congr fun x hx => (h x hx).tick z w

variable {k : ℕ} {h l : ℝ}

lemma Ringing.poster (g : Ringing X r) (hv : ∀ z, (r z).Valid k h l) (hn : 0 ≤ h) :
    ∃ s : List (Bulb X ι), (∀ a ∈ s, a.Lit (h + h)) ∧
      ∀ z, ∀ D ≥ h + h, (r z).mix D live = Bulb.image s D z := by
  obtain ⟨v, e, t⟩ := g.bells
  simp only at e
  obtain ⟨w, wL, wE⟩ := g.last.bulbs (h + h) (add_nonneg hn hn)
  have sub z x (hx : x ∈ v) : x z ∈ (r z).bells := (e z).symm ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
  choose! s sL sE using fun x hx => (t x hx).bulbs (fun z => (hv z).air _ (sub z x hx))
  refine ⟨w ++ v.flatMap (fun x => Finset.univ.toList.flatMap (s x)), ?_, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_flatMap]
    exact ⟨wL, fun x hx b _ => sL x hx b⟩
  · intro z D hd
    apply eq_of_forall_ge_iff
    intro M
    have hp := (hv z).live
    rw [Bulb.image_le]
    simp only [List.forall_mem_append, List.forall_mem_flatMap]
    rw [← wE]
    constructor
    · intro H
      obtain ⟨a, b, c⟩ := mix_le.mp H
      refine ⟨⟨b, fun x hx t _ => ?_⟩, a⟩
      have lag := lag_melt (hv z).ribbon_fit (hp.trails (hv z) hd)
        ((mem_rib _ (b := t)).mpr (sub z x hx))
      exact (sE x hx t z D hd M (lag.trans (le_sup_left.trans H))).mp (c _ (sub z x hx) t)
    · rintro ⟨⟨b, c⟩, a⟩
      refine (hp.test (hv z) hd).mpr ⟨a, b, ?_⟩
      rw [e, List.forall_mem_map]
      exact fun x hx t lag => (sE x hx t z D hd M lag).mpr (c x hx t (by simp))

lemma Ringing.stable (g : Ringing X r) (hv : ∀ z, (r z).Valid k h l) (hn : 0 ≤ h)
    (z : X.Pt) (U : ℝ) :
    ∀ᶠ z' in 𝓝 z, ∀ D ∈ Set.Icc (h + h) U, (r z').mix D live = (r z).mix D live := by
  obtain ⟨s, hl, e⟩ := g.poster hv hn
  obtain ⟨x, hx, d⟩ := g.last
  have le w D (hD : h + h ≤ D) : span D (x w) ≤ Bulb.image s D w := by
    rw [span_eq, ← d, ←e w D hD]
    have a := mix_le.mp (le_refl ((r w).mix D live))
    exact sup_le a.2.1 a.1
  filter_upwards [Bulb.stable hx hl le z U] with z' t D hD
  rw [e z' D hD.1, e z D hD.1, t D hD]

end Pass

lemma Shine.edge {X : Sheet p} {x : X.Pt → Fr p ι} (h : Shine X x) (D : ℝ) :
    ∀ᶠ n in atTop, ∀ z,
      SubAt D (x z) (rat (Grid.top p ι n)) ∧ SubAt D (rat (Grid.bot p ι n)) (x z) := by
  obtain ⟨y, hy, e⟩ := h
  filter_upwards [hy.edge D] with n hn z
  have d : span D (x z) = span D (y z) := by rw [span_eq, span_eq, e]
  rw [←span_le, ←span_le, d, span_le, span_le]
  exact hn z

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
