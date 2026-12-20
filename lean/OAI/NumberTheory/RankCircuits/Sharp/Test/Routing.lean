module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Tags
public import OAI.NumberTheory.RankCircuits.Sharp.Test.DepthGauge
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Lane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open NumberField Encoder Real

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable {I J : Type}

/-- A signal is routed from payloads and sensors if any tracker
on these inputs *at required slices* succeeds on the output.
A sensor slice is usable when

* if output slice in tag band, this slice in sensor band;
* in soft mode, sensor price (mass × frequency) is covered
  by one token's share.

`c` is the base band used to set an output depth target
(not necessarily the band b for tagging). -/
structure Routed (soft : Bool) (m L : ℕ) (a : ℝ) (b c : Band) (ε : ℝ)
    (msg : J → α → 𝓞 K) (band : I → Band) (x : I → α → 𝓞 K)
    (y : α → 𝓞 K) : Prop where
  scale : Scale m L a
  slack : 0 ≤ ε
  track (T : u.R.Track) (o : u.R.Point) :
    (∀ j, T.On 0 (u.hear (msg j))) →
    (∀ i (s : u.R.Point),
      (o.r ∈ b.scale L → s.r ∈ band i) →
      (soft = true → s.r * (a*(band i).mu) ≤ (o.r/L) * (a*c.mu+ε)) →
      T.port 1 s.r (s.e (u.hear (x i)))) →
    T.port m o.r (o.e (u.hear y))

namespace Routed

variable {u} {soft : Bool} {m L : ℕ} {a ε : ℝ} {b c : Band}
    {msg : J → α → 𝓞 K} {band : I → Band}
    {x : I → α → 𝓞 K} {y : α → 𝓞 K}

lemma tag [PrismAPI] (r : u.Routed soft m L a b c ε msg band x y)
    {v : FinEmb K p} (hx : ∀ i, u.Tagged v (band i) 1 (x i)) :
    u.Tagged v (b.scale L) m y := by
  intro o lo hi
  refine r.track (u.tagTrack v) _ (fun _ _ => u.tag_free ..) ?_
  intro i s where_ _
  obtain ⟨l,h⟩ := where_ ⟨lo,hi⟩
  exact hx i s l h

lemma paid (r : u.Routed soft m L a b c ε msg band x y)
    (hs : soft = true) {σ : ℝ} (hσ : 0 ≤ σ) (D anchor : ℝ)
    (hp : ∀ j, u.Paid (σ*D - anchor) (msg j))
    (hx : ∀ i, u.Paid (σ*(D - a*(band i).mu) - anchor) (x i)) :
    u.Paid (σ*(D - (rate m L a c + ε)) - anchor) y := by
  intro o
  let fee := σ * ((o.r/L) * (a*c.mu+ε))
  have done := r.track (u.depthTrack (σ*D-anchor) fee) o
  dsimp only [depthTrack] at done
  refine u.depth_mono ?_ (done ?_ ?_)
  · have hm : (m:ℝ)/L ≤ 1 := by cash [r.scale.pos,r.scale.lower]
    dsimp [rate, fee]
    have hn : 0 ≤ σ * o.r * ε := mul_nonneg (mul_nonneg hσ o.pos.le) r.slack
    cash only [mul_le_mul_of_nonneg_left hm hn]
  · intro j s
    simpa using hp j s
  · intro i s _ cost
    refine u.depth_mono ?_ (hx i s)
    dsimp [fee]
    cash only [hσ,cost hs]

/-- Convert a window around the scaled frequency into routing
conditions. -/
lemma routing {slot δ s o : ℝ} {k : Band} (hl : 0 < L)
    (ho : 0 < o) (hs : 0 < s)
    (h : |log s - (log o - log L + log slot)| ≤ δ)
    (supply : ∀ w, 0 < w → |log w - log slot| ≤ δ →
      (b.scale w).Inside k ∧ (soft = true → w * (a*k.mu) ≤ a*c.mu + ε)) :
    (o ∈ b.scale L → s ∈ k) ∧
    (soft = true → s * (a*k.mu) ≤ o/L * (a*c.mu + ε)) := by
  let w := s / (o/L)
  have hw : 0 < w := by unfold w; positivity
  have e : w * (o/L) = s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨inside,g⟩ := supply w hw (by dsimp [w]; lcash)
  rw [← e]
  constructor
  · intro hb
    exact inside.subset ((b.mul_mem_scale hw _).mpr
      ((b.mul_mem_scale (by positivity : (0:ℝ) < L) _).mp (by
        rwa [mul_div_cancel₀ o (by positivity)])))
  · intro soft
    rw [mul_comm w, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g soft) (by positivity)

end Routed
end Radio

end OAI.NumberTheory.RankCircuits.Sharp
