module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable
public import OAI.NumberTheory.Langlands.LatticeModifications.Cold
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Veil

/-!
# Seed scanner trial and slack accounting
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable

open CategoryTheory.Langlands
open Rates Real Pin Lathe

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {x : Chip} {m : Micro} {L : Lathe c x m}
  {u : ℝ} {T : Type} (B : Turntable L u T)
  {I : Type} [Fintype I]
  {K δ : ℝ}

/-- Allowed fee overrun on one targeted entry. -/
noncomputable def slip (m : Micro) (u : ℝ) := 4 * u * pad m

/-- Allowed error in the worker charges, per such use. -/
noncomputable def toll (m : Micro) (u : ℝ) := 4 * m.coldTol u

lemma slip_pos (m : Micro) (hu : 0 < u) : 0 < slip m u :=
  mul_pos (by positivity) (pad_pos m)

lemma toll_pos (m : Micro) (hu : 0 < u) : 0 < toll m u :=
  mul_pos (by norm_num) (mul_pos hu (exp_pos _))

include B

lemma balanced [Fintype T] (hk : 0 < K) (hδ : m.Wrap δ)
    (card : Fintype.card I ≤ m.lg * K)
    (total : Fintype.card (B.Group × I) ≤ exp (m.lg ^ 20)) :
    B.coupon.Balanced I K (u * saleLeak m) (slip m u) (toll m u) δ := by
  unfold Coupon.Balanced
  simp only [coupon]
  growth unfold [slip,pad,toll,Micro.coldTol,saleLeak,jump]
    [hk,card,total,B.hu,L.hm,hδ]

private lemma gain {p : ℝ} (hp : 0 < p) (hk : 0 < K) (hδ : m.Wrap δ) (h : δ ≤ 1/2)
    (card : Fintype.card I ≤ m.lg * K) :
    p * ((1-δ)^2 * K) * B.coupon.step + Fintype.card I * (p * u * saleLeak m) ≤
      B.lift * ((1-δ) * K * p) := by
  suffices Fintype.card I * (p * u * saleLeak m) ≤
      (δ-notch m)*(1-δ)*K*p*B.coupon.step by
    unfold lift; linarith only [this]
  have ht : δ/2 ≤ δ-notch m := by
    have s : notch m ≤ δ/2 := by growth unfold [notch] [L.hm,hδ]
    linarith
  simp only [coupon]
  growth unfold [saleLeak,jump] [L.hm,hδ,hp,hk,B.hu,card,ht,show 1/2 ≤ 1-δ by linarith]

variable [GenericKit.{0}] {J : LabelKit} {R : RateAtlas J} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C]
  {D : Vox R p C} {w : Chassis c}

lemma trial
    (hr : D.RankLaw) (score : ℝ)
    (hk : 0 < K) (hδ : m.Wrap δ) (h : δ ≤ 1/2)
    (card : Fintype.card I ≤ m.lg * K)
    (songs : B.Group × I → w.Songs p m none)
    (desk : ∀ g : B.Group, ∃ b r, ∃ d : D.Desk x u (u * L.top) score b (B.rebate g r),
      dist 0 b ≤ u / (m.M * m.lg^100) ∧ r ≤ u/m.lg ∧
      (∀ j : B.Group × I, B.Should 0 b r g j.1 (D.songDir x (songs j))) ∧
      d.Gains (fun i => songs (g,i)) ((1-δ) * K * m.leafTail score)) :
    B.coupon.Trial (fun j => genRed (u * L.top) (D.leaf x (songs j) score))
      (m.leafTail score) ((1-δ)^2 * K) (u * saleLeak m) := by
  have hp := m.leafTail_pos score
  refine ⟨hp.le, fun _ => (thick_red (mul_pos B.hu L.bound.pos) _).le.trans (hr.leaf_le ..),
    mul_nonneg B.hu.le (saleLeak_pos m).le, fun g => ?_⟩
  obtain ⟨b,r,d,hs,hi,hq,hg⟩ := desk g
  refine ⟨d.base, fun j => ?_, ?_⟩
  · have hb := d.low _ _ (B.quiet (hq j))
    rw [genTail,sub_sub_cancel,saleTol,mul_assoc] at hb
    exact hb
  · have hv := hg (fun i => B.live_here hi hs g _) B.lift_pos.le B.lift_le
      (fun i => B.loud (hq (g,i)))
    simp only [genTail,sub_sub_cancel,saleTol] at hv
    exact le_of_add_le_add_right ((B.gain hp hk hδ h card).trans hv)

end OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable
