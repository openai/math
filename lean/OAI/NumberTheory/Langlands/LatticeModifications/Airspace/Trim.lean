module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Post

/-!
# Trimming a sticker for a two-price comparison

Select on vertical fee difference without needing a positive minimum
where positive. We can dock the higher sticker down by a small constant;
this affects neither the gradient nor the supply estimate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Scene Campaign Filter _root_.Topology FieldSetup.Scope AG Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  (a : Airspace s) (P : Dome (l.imprint hΩ) a.fan) (n : ℕ)

variable {a P n} {j : ℝ} {d : P.Fees} {f : s.Pair → ℝ} {δ : ℝ}

lemma Card.trim (c : a.Card P n) (ink : a.Inks P n d f) (δ : ℝ) :
    a.Inks P n (d - a.flat P δ) (fun x => f x - δ) := by
  intro z x L R hx
  rw [map_sub,c.survey_flat _ _ hx,ink z x L R hx]

lemma Card.select (c : a.Card P n) {e : P.Fees} (z) {x} (hx : x ∈ (a.season n).here)
    (h : a.sticker P n j e z x < a.sticker P n j (d - a.flat P δ) z x) :
    δ ≤ P.survey (a.season n) z x (d-e) := by
  rw [c.sticker_here _ _ _ hx,c.sticker_here _ _ _ hx,map_sub,c.survey_flat _ _ hx] at h
  rw [map_sub]
  exact (lt_sub_comm.mp (lt_of_add_lt_add_left h)).le

variable [Roofs]

variable (a P n j) in
structure Radiant (d : P.Fees) : Prop extends a.Bright P n j d where
  trim {δ : ℝ} : |δ| ≤ 1 → a.Bright P n j (d - a.flat P δ)

lemma Beacon.radiant (h : a.Beacon P n) {b : ℝ} (ink : a.Inks P n d f)
    (bd : ∀ x, |f x| ≤ b) (l : a.Light n j (b+1)) : a.Radiant P n j d where
  toBright := h.bright ink (fun x => (bd x).trans (le_add_of_nonneg_right zero_le_one)) l
  trim hδ := h.bright (h.toCard.trim ink _)
    (fun x => (abs_sub _ _).trans (add_le_add (bd x) hδ)) l

variable {I : Type*} {Z : I → Type*} {U : UFrame I} {E : Type*}
  [Lattice E] [Ranked E] [Lowers E] [OrderBot E]

lemma Radiant.lower (h : a.Radiant P n j d)
    {G : Registry Z (a.season n).Pair (l.Imprint Ω)} {B : Surface (U.Sky Z) E}
    (rich : B.Rich (G.country U)) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    lower δ (G.bid B (a.post P n j d)) ≤ G.bid B (a.post P n j (d - a.flat P δ)) := by
  rw [Registry.lower_bid rich h.capped lo]
  refine Registry.bid_mono rich (h.trim (by rwa [abs_of_nonneg lo])).capped fun z x => ?_
  by_cases hx : x ∈ (a.season n).here
  · unfold post Sticker.atD
    rw [h.toCard.sticker_here _ _ _ hx,h.toCard.sticker_here _ _ _ hx,
      map_sub,h.toCard.survey_flat _ _ hx,add_sub_assoc]
  · rw [post_of_notMem _ _ _ hx,post_of_notMem _ _ _ hx]
    exact sub_le_self _ lo

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
