module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Pod
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Wave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Signal strength in the displaced sweep tests

Crossings give a lower bound through a full comparison.
The loss is controlled separately at the current slot and others.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

open scoped BigOperators

variable {K : Type} [NormedField K] {N : ℕ} [NeZero N] [Scope] [Clock]


/-- Worst individual test loss (also high sign's squared power
in literal constructions). -/
def share (a : Pad K) := (a.layers : ℝ)⁻¹

omit [NormedField K] [Scope] [Clock] in
lemma share_nn (a : Pad K) : 0 ≤ share a := by unfold share; positivity

/-- Budget a common loss plus an extra allowance at the pivot. -/
lemma average (f : ∀ [Tick], Fin N → ℝ) (i : ∀ [Tick], Fin N)
    (x y : ∀ [Tick], ℝ)
    (h : ∀ j : ∀ [Tick], Fin N,
      (Often (i = j) → ink (f j) ≤ ink (x+y)) ∧ (Often (i ≠ j) → ink (f j) ≤ ink y)) :
    ink (𝔼 j, f j) ≤ ink (x/N + y) := by
  refine (ink_avg_mono (g:= fun j => (if i = j then x else 0) + y) ?_).trans
    (ink_congr ?_).le
  · intro j
    by_cases e : Often (i=j)
    · refine ((h j).1 e).trans (ink_congr ?_).le
      pulse [e] with e; rw [ite_eq_left e]
    · refine ((h j).2 (often_not.mpr e)).trans (ink_congr ?_).le
      pulse [often_not.mpr e] with e; rw [ite_eq_right e,zero_add]
  · pulse
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_eq_sum_div_card]; simp

omit [NeZero N] in
private lemma leakage [Tick] {m : Map} {T : ℝ} (h : m.Good T)
    (i j : Fin N) (r : Row) {L : Mill} (g : L.Works)
    (P : Finset Nat.Primes) (fee : mass P ≤ m.w / (2*N)) :
    𝔼 u, ∑ p ∈ P, weight L .low (m.lo j u) (m.hi i r) p ≤ 1 / N := by
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun p _ => expect_weight _ g .low (h.low j) (h.hi i r) p).trans ?_
  rw [← Finset.sum_div,← Finset.mul_sum]
  change 2 * mass P / m.w ≤ _
  rw [div_le_iff₀ h.width]
  have e : 1/(N:ℝ)*m.w = 2*(m.w/(2*N)) := by ring
  rw [e]; gcongr

variable {phase : PhaseBase K} {s : Seq K}
  {T : ∀ [Tick], ℝ} {m : ∀ [Tick], Map}
  {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} {d : ∀ [Tick], Deck L a}

variable (c : Course T phase s N a m) (g : Enabled T phase s d)
  {k : ∀ [Tick], ℕ} (hk : Often (k < a.layers)) (i : ∀ [Tick], Fin N)
  (r : ∀ [Tick], Row) {θ : ∀ [Tick], Fin a.digits → K}
  (key : Often (m.Key T phase s N a k θ))

include c g hk key

omit [NeZero N] in
private lemma packet (j : ∀ [Tick], Fin N) :
    ink (if i = j then -1/(a.layers:ℝ) else 0) ≤
      ink (𝔼 u, pool (zone T) (d.x (m.lo j u) (Map.turn k i.val j)) (d.y (m.hi i r) θ)) +
        ink (share a / N) := by
  let floor : ∀ [Tick], ℝ := -1/(a.layers:ℝ)
  let f : ∀ [Tick], ℝ := if i = j then floor else 0
  obtain ⟨P,b⟩ := Often.choose (show Often (∃ bad : Finset Nat.Primes,
      mass bad ≤ m.w / (2*N) ∧
      (i ≠ j → ∀ p ∈ m.region T i j, p ∉ bad →
        a.stops phase (s p 1) θ (Map.turn k i.val j))) from by
    pulse [key,c.good] with q h
    by_cases e : i = j
    · refine ⟨∅,?_,fun ne => (ne e).elim⟩
      simp only [mass,Finset.sum_empty]
      have := h.width; positivity
    · obtain ⟨_,v,w⟩ := q.stops i j e
      exact ⟨_,v,fun _ => w⟩)
  have mf : Moderate base (glim f) := by
    apply moderate_one.of_abs_le
    pulse [c.valid] with h
    have : 1 ≤ (a.layers:ℝ) := by exact_mod_cast h.layers
    simp only [f,floor,abs_one]
    split
    · rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith)]
      rw [div_le_iff₀ (by linarith),one_mul]; exact this
    · norm_num
  let count : ∀ [Tick], Row → ℝ := fun u =>
    ∑ p ∈ P, weight L .low (m.lo j u) (m.hi i r) p
  have row (u : ∀ [Tick], Row) : ink f ≤ ink
      (pool (zone T) (d.x (m.lo j u) (Map.turn k i.val j)) (d.y (m.hi i r) θ)
        + count u * |f - floor|) := by
    have l := c.lo j u
    have h := c.hi i r
    refine pool_loss g.works (c.fast i r j u g.toGround)
      (g.bench l).1 (g.bench h).2 mf ?_
    intro p hp aa
    have e := g.crossing l h hp aa ((steps_turn hk (p:=i.val)).le j)
      (θ:=θ) (by pulse [key] with q; exact q.permits)
    refine ⟨fun good => ?_,fun _ => e.1⟩
    by_cases same : Often (i=j)
    · refine le_trans (ink_le ?_) e.1
      pulse [same] with h; exact (ite_eq_left h).le
    · refine le_trans (b:=0) ?_ (e.2.1 ?_)
      · rw [← ink_zero]
        apply ink_le; pulse [often_not.mpr same] with h; exact (ite_eq_right h).le
      · pulse [often_not.mpr same,b,c.good,g.works,aa,good] with d v g w z p
        exact v.2 d _ (g.region _ _ _ _ _ w z) p
  have s := le_ink_avg (f:=fun u =>
      pool (zone T) (d.x (m.lo j u) (Map.turn k i.val j)) (d.y (m.hi i r) θ)
        + count u * |f - floor|) row
  simp only [Finset.expect_add_distrib, ← Finset.expect_mul, ink_add] at s
  refine s.trans (add_le_add le_rfl (ink_le ?_))
  pulse [b,c.good,g.works] with v g w
  rw [div_eq_mul_one_div, mul_comm (share a)]
  refine mul_le_mul (leakage g i j r w P v.1) ?_ (abs_nonneg _) (by positivity)
  have eq : floor = -share a := by simp [floor,share,div_eq_mul_inv]
  unfold f
  rw [eq]
  split <;> simp [abs_of_nonneg (share_nn a), share_nn a]

lemma signal {z : ∀ [Tick], L.F.board.Flag d.A}
    (hz : Steam (m.pod (N:=N) d (Map.turn k i.val)) z) :
    ink (-(2 * share a / N)) ≤ dot ((L.atBand .high (m.hi i r)).flag z) (d.y (m.hi i r) θ) := by
  let x : ∀ [Tick], Fin N → ℝ := fun j =>
    𝔼 u, pool (zone T) (d.x (m.lo j u) (Map.turn k i.val j)) (d.y (m.hi i r) θ)
  have h := hz.send (.refl d.A) (g.bench (c.hi i r)).2 (zone T)
    (fun j => c.fast i r j.1.1 (j.1.2,j.2) g.toGround)
    (g.high (c.hi i r) (θ:=θ) (by pulse [key] with q; exact q.permits))
  simp only [Rack.run_refl] at h
  have e : glim ((m.pod (N:=N) d (Map.turn k i.val)).send (zone T) (.refl _) (d.y (m.hi i r) θ)) =
      glim (𝔼 j, x j) := by
    pulse
    rw [Map.pod,Recipe.send,d.mean]
    simp only [Rack.run_refl]
    rfl
  rw [ink_congr e] at h
  refine le_trans (ink_congr ?_).le ((ink_avg_mono
    (f:=fun j => (if i = j then -1/(a.layers:ℝ) else 0) - share a / N) (g:=x) ?_).trans h)
  · pulse
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      Finset.expect_eq_sum_div_card]
    simp [share]
    ring
  · intro j
    rw [ink_sub, sub_le_iff_le_add]
    exact packet c g hk i r key j

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
