module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Fuel
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.GoldRuns
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Yield of corner tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Dust Mirror
open scoped Ac

variable {α : Type} [DecidableEq α]

def bits (J : Finset α) := (Fintype.card (Bits J) : ℝ)
def pairs (J : Finset α) := (Fintype.card (Pair J) : ℝ)

def yieldRate (J : Finset α) (δ x : ℝ) :=
  (1-δ)*(x - (Rack.smoke J + bits J + pairs J)*δ)


def winsRate (J : Finset α) (w : Rack.Fog) (δ x : ℝ) :=
  (1-δ)*(x - (Rack.haze J w + bits J + pairs J)*δ)

variable {A : Gear} {m : Mill A.N α} {F : Finset α} {S J : Finset (Finset α)}
  {X : A.N} {V W : Pair J → A.N}
  {f : Fork J (fun j : S => m.double j) X V W}
  {x : ∀ j : S, Spigot (m.double j)} {n : Mixer (fun j : S => m.double j)}
  {H : A.c.Cut X} {r : Rail A.g X} {a : ∀ i, Band A.g (V i)}
  {b : ∀ i, Screen A.g (W i)}
  {s t h u δ L M N : ℝ} {D : Pair J → ℝ}

private lemma lower_total {w : Rack.Fog}
    (hr : t*u*(L-δ) ≤ r.span)
    (hr' : t*u*(L-M-δ) ≤ (r.lastBand J.card).spanUnder H)
    (ha : ∀ i, t*u*(D i - δ) ≤ (a i).span) :
    t*u*(bits J*L - M + (∑ i, D i) - (Rack.haze J w + bits J + pairs J)*δ) ≤
      Rack.total r a H - Rack.haze J w*(δ*(t*u)) := by
  have : Nonempty (Bits J) := ⟨Bits.top _⟩
  have hb : 1 ≤ (Fintype.card (Bits J) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Bits J)
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at k
  unfold Rack.total bits pairs
  linarith only [k, hr', mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hb)]

private lemma spread {w p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hd : δ ≤ 1)
    (hh : 0 ≤ h) (hst : s+t ≤ δ*h)
    (hw : (h-s-t)*(t*u*w) ≤ t*p) :
    h*u*((1-δ)*w) ≤ p := by
  rcases le_total (u*w) 0 with k|k
  · rw [show h*u*((1-δ)*w) = (h*(1-δ))*(u*w) by ring]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh (sub_nonneg.mpr hd)) k).trans hp
  · apply le_of_mul_le_mul_left _ ht
    rw [show t*(h*u*((1-δ)*w)) = (h*(1-δ))*(t*u*w) by ring]
    apply le_trans _ hw
    exact mul_le_mul_of_nonneg_right (by linarith only [hst]) (by
      rw [mul_assoc]; exact mul_nonneg ht.le k)

lemma Rack.Win.warms
    {E : A.N} {V W : Pair J → A.N}
    {R : Rack J E X V W} {a : ∀ i, Band A.g (V i)} {b : ∀ i, Screen A.g (W i)}
    {w : Rack.Fog}
    (win : R.Win r a b w (δ*(t*u)))
    (one : A.c.rank E = 1)
    (hr : t*u*(L-δ) ≤ r.span)
    (hr' : t*u*(L-M-δ) ≤ (r.lastBand J.card).spanUnder H)
    (ha : ∀ i, t*u*(D i - δ) ≤ (a i).span)
    (roll : ∀ i, (b i).Roll s t) (hs : 0 ≤ s) (ht : 0 < t) (hst : s+t ≤ δ*h)
    (hd : δ ≤ 1) (hh : 0 ≤ h) (hw : h ≤ A.g.W) :
    h*u*winsRate J w δ (bits J*L - M + (∑ i, D i)) ≤ R.price A.g H h := by
  apply spread ht (A.c.cost_nonneg ..) hd hh hst
  have thick := hst.trans (mul_le_of_le_one_left hh hd)
  exact (mul_le_mul_of_nonneg_left (lower_total hr hr' ha) (by linarith only [thick])).trans
    (win.flame H one roll hs ht thick hw)

lemma Fork.Valid.heat [BoardKit] (hf : f.Valid)
    (gold : m.Gold A F) (sub : S ⊆ F.powerset)
    (hn : n.Runs A.c.rank x)
    (test : (f.rack n).Tested r a b (δ*(t*u)))
    (hr : t*u*(L-δ) ≤ r.span)
    (hr' : t*u*(L-M-δ) ≤ (r.lastBand J.card).spanUnder H)
    (ha : ∀ i, t*u*(N-δ) ≤ (a i).span)
    (roll : ∀ i, (b i).Roll s t) (hs : 0 ≤ s) (ht : 0 < t) (hst : s+t ≤ δ*h)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hh : 0 ≤ h) (hw : h ≤ A.g.W) (hu : 0 ≤ u) :
    h*u*yieldRate J δ (bits J*L - M + pairs J*N) ≤
      (f.rack (duet m S)).price A.g H h := by
  have runs := gold.valid.duos_runs gold.light sub Subtype.val_injective Subtype.property
  apply le_trans _ (hf.price_le A.g H h runs hn (fun j =>
    gold.duo_beats (Finset.singleton_subset_iff.mpr (sub j.prop))
      (Finset.mem_singleton_self _) (hn.single _)))
  have flame := (test.win (by positivity)).warms (D := fun _ => N)
    hn.one hr hr' ha roll hs ht hst hd' hh hw
  simpa only [winsRate, Rack.soot_haze, yieldRate, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, pairs] using flame

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
