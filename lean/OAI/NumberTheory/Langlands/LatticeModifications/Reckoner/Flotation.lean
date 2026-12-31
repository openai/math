module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.HighWater
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.FBWin
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands Combinatorics.Langlands

open Filter
open scoped Ac

set_option autoImplicit false

variable {I : Type} [GenericKit.{0}] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {X : I → Type}

variable {U : UFrame I} (c : Capsule (fun _ => C) X)

/-- Ideal offers, available at any height. -/
def beacon : Helm c where
  Setting := Unit
  long _ _ _ := True
  offer i x _ := buoy c i (c.cut i x)

omit [GenericKit] [TauDepth C] [Measured C] [LengthComplete C] in
private theorem push_sup {A B : C} (f : Mor A B) {N : ℕ} (t : Fin N → Sb A) :
    f.push (Finset.univ.sup t) = Finset.univ.sup (fun j => f.push (t j)) :=
  le_antisymm
    ((f.gc ..).mpr (Finset.sup_le fun _ h => (f.gc ..).mp
      (Finset.le_sup (f := fun j => f.push (t j)) h)))
    (Finset.sup_le fun _ h => f.push_mono (Finset.le_sup h))

theorem buoy_eq {i} {w h} (k : Sb (gen C (c.bundle i))) (hw : h ≤ w) :
    buoy c i k w h = (up (c.bundle i) hw).push (genRed h k) := by
  rw [← genRed_up k hw, Mor.push_pull, (exact_up_tau _ hw).range, TauDepth.tau_ker]
  rfl

theorem buoy_full (i) (k : Sb (gen C (c.bundle i))) (w) :
    buoy c i k w w = genRed w k := by
  rw [buoy_eq c k le_rfl, up_rfl, Mor.aid_push]

theorem buoy_gap {i w h} (a b : Sb (gen C (c.bundle i))) (hh : 0 < h) (hw : h ≤ w) :
    gap (buoy c i a w h) (buoy c i b w h) ≤ gap a b * h := by
  rw [buoy_eq c _ hw, buoy_eq c _ hw]
  apply (Mor.gap_push ..).trans
  apply ((genRedMono h _).gap_le a b).trans_eq
  rw [genRedMono_scale, max_eq_left hh.le, mul_comm]

private def broad {i} {N} (x : Fin N → X i) (h : ℝ) :=
  Finset.univ.sup fun j => genRed h (c.cut i (x j))

private theorem wake {i N w h} (x : Fin N → X i) (hw : h ≤ w) :
    (beacon c).flood x () w h = (up _ hw).push (broad c x h) := by
  unfold broad Helm.flood beacon
  rw [push_sup]
  refine Finset.sup_congr rfl fun _ _ => buoy_eq c _ hw

private theorem narrow {i N h h'} (x : Fin N → X i) (z : h ≤ h') :
    (down _ z).push (broad c x h') = broad c x h := by
  unfold broad
  rw [push_sup]
  exact Finset.sup_congr rfl fun _ _ => genRed_down ..

omit [GenericKit] in
/-- Passing a budget error through individual errors. -/
theorem each_wake (B ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m u h : ℝ) (N : ℕ),
      0 < u → 0 < h → N * m ≤ B * u →
      (∑ _j : Fin N, (δ * m * h)) ≤ ε * u * h := by
  let a := max B 1
  have ha : 0 < a := zero_lt_one.trans_le (le_max_right ..)
  let δ := ε / a
  have hp : 0 < δ := div_pos hε ha
  refine ⟨δ,hp,?_⟩
  intro m u h N hu hh hm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, mul_left_comm]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  calc
    δ * (N * m) ≤ δ * (a * u) :=
      mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hu.le)) hp.le
    _ = ε * u := by rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']

variable {c} {all haven : ℕ → ∀ i, X i → Prop}
  {k : ∀ i, Sb (gen C (c.bundle i))}
  {v : ℝ}

private theorem gallery (ak : c.Award U all v k)
    (n : ℕ) (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ (N : ℕ) (x : Fin N → X i), (∀ j, all n i (x j)) →
      N * c.mass i ≤ B * c.unit i → ∀ h : ℝ, 0 < h →
        gap (broad c x h) (genRed h (k i)) ≤ ε * c.unit i * h := by
  obtain ⟨δ,p,e⟩ := each_wake B ε hε
  filter_upwards [ak.hits n δ p] with i a N x hx m h hh
  refine (gap_sup_left ..).trans ?_
  apply le_trans _ (e _ _ _ _ (c.unit_pos i) hh m)
  refine Finset.sum_le_sum fun j _ => ?_
  refine ((genRedMono h _).gap_le ..).trans ?_
  rw [genRedMono_scale, max_eq_left hh.le, mul_comm h]
  exact mul_le_mul_of_nonneg_right (a _ ⟨_,hx j,rfl⟩) hh.le

private theorem buoyancy {i} {h ε : ℝ} (hh : 0 < h)
    (e : Sb (win h (c.bundle i)))
    (l : (v - ε / 3) * (h * c.unit i) ≤ rk e)
    (g : gap e (genRed h (k i)) ≤ ε / 3 * c.unit i * h)
    (f : rk (k i) ≤ (v + ε / 3) * c.unit i) :
    gap (genRed h (k i)) e ≤ ε * c.unit i * h := by
  rw [gap, rk_genRed, max_eq_left hh.le, inf_comm]
  rw [gap] at g
  linarith only [l,g,mul_le_mul_of_nonneg_left f hh.le]

/-- HighWater criterion: hits, fits, and lower array lengths from the haven. -/
theorem byLengths (sub : ∀ n i x, haven n i x → all n i x)
    (ak : c.Award U all v k) (low : c.WindowLower U haven v) :
    HighWater U c (beacon c) k all haven where
  covers n B ε p := by
    filter_upwards [gallery ak n B ε p] with i g N x hx m w h d hp hw _
    cases d
    rw [buoy_eq _ _ hw, wake _ _ hw]
    exact (Mor.gap_push ..).trans (g N x hx m h hp)
  recovers ε p := by
    have p' := div_pos p (show (0 : ℝ) < 3 from by norm_num)
    obtain ⟨n,B,b⟩ := low _ p'
    refine ⟨n,n,B,?_⟩
    filter_upwards [b, gallery ak n B _ p',ak.fits _ p'] with i b g f
    obtain ⟨N,x,hx,m,l⟩ := b
    have s j := sub _ _ _ (hx j)
    refine ⟨N,x,fun j => ⟨s j,hx j⟩,m,?_⟩
    intro w h d hp hw _
    cases d
    rw [buoy_eq _ _ hw, wake _ _ hw]
    apply (Mor.gap_push ..).trans
    rw [← narrow c x (le_max_left h 1), ← genRed_down (k i) (le_max_left h 1)]
    have hm := hp.trans_le (le_max_left h 1)
    exact (Mor.gap_push ..).trans
      (buoyancy hm _ (l _ (le_max_right ..)) (g _ _ s m _ hm) f)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
