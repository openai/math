module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Routing
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Frozen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open NumberField Encoder Real

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable {ϖ : 𝓞 K} {m L : ℕ} {a ε : ℝ} {b c : Band}

open Crown.Fuel (seedPrecision)

/-- Per lane, abstract postcondition of the seed gate
localized at one radio. -/
def Seeded (ϖ : 𝓞 K) (m : ℕ) (ε : ℝ)
    (x msg : Fin L → α → 𝓞 K) (y : α → 𝓞 K) :=
  Crown.Prefix m (seedPrecision ε) (ϖ:K) (fun _ => 1)
    (fun i => u.hear (x i)) (fun i => u.hear (msg i)) (u.hear y)

/-- Slack makes the narrow frequency window cheap. -/
lemma seed_slack (ha : 0 < a) (fb : Fit a b) (fc : Fit a c)
    (hε : 0 < ε) (h1 : ε ≤ 1) (lo : c.a + ε*a ≤ b.a) (hi : b.b + ε*a ≤ c.b)
    {w : ℝ} (hw : 0 < w) (h : |log w| ≤ exp (-4*seedPrecision ε)) :
    (b.scale w).Inside c ∧ w * (a*c.mu) ≤ a*c.mu + ε := by
  have near := h.trans (Crown.Fuel.seed_small hε h1)
  have e : |w-1| ≤ ε/4 := by
    have lt := log_le_sub_one_of_pos hw
    have gt := log_le_sub_one_of_pos (inv_pos.mpr hw)
    rw [log_inv] at gt
    cash only [lt,gt,hw,near,hε,h1]

  constructor
  · rw [Band.Inside,b.a_scale hw,b.b_scale hw]
    constructor <;> cash [b.lt,b.pos,fb.upper]
  · have : a*c.mu ≤ 2 := by cash [fc.lower,c.pos'] unfold [Band.mu]
    cash [c.mu_pos]

variable {u} {x msg : Fin L → α → 𝓞 K} {y : α → 𝓞 K}

lemma Seeded.routed (h : u.Seeded ϖ m ε x msg y)
    (hs : Scale m L a) (fb : Fit a b) (fc : Fit a c)
    (hε : 0 < ε) (h1 : ε ≤ 1) (lo : c.a + ε*a ≤ b.a) (hi : b.b + ε*a ≤ c.b) :
    u.Routed true m L a b c ε msg (fun _ => c) x y :=
  ⟨hs,hε.le,fun T o hm sensor =>
    Crown.Prefix.track h T o (by
      intro i s near
      refine (Routed.routing (slot := 1) (hs.pos.trans_le hs.lower) o.pos s.pos
        (by simpa using near) ?_).elim (sensor i s)
      intro w hw small
      exact (seed_slack hs.freq fb fc hε h1 lo hi hw (by simpa using small)).imp_right
        (fun g _ => g)) hm⟩

/-- Collapse both sources if output vanishes in the test and the two
sources are tied (also in the local noise sense). -/
lemma Seeded.collapse {u : Radio K S two α} {r : ℕ} (d : u.Decoder ϖ r)
    (h : u.Seeded ϖ m ε x msg y)
    (tie : ∀ i, u.Frozen d.hue (x i - msg i)) (gone : u.Frozen d.hue y)
    (i : Fin L) :
    u.Frozen d.hue (msg i) ∧ u.Frozen d.hue (x i) := by
  have e : d.hue.Like (u.hear y) 0 := by
    rw [Stage.Hue.Like,sub_zero]
    exact (u.frozen_oa _ _).mp gone
  have key : u.Frozen d.hue (msg i) := by
    rw [d.frozen_quiet]
    refine d.quiet_of_level _ fun n => Crown.Prefix.decode h d.decoding
      (fun j => by simp only [one_smul]; exact (u.like ..).mpr (tie j))
      (fun _ => d.level_zero _) e (Stage.Port.On.zero) i
  refine ⟨key,fun a b blind => ?_⟩
  simpa [key blind] using tie i blind

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
