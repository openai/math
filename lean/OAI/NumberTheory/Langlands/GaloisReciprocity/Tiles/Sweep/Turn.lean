module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Signal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Depot
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Euler
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Cost of one turn

Change of response strength is controlled by comparing supports.
The relevant change of pairing is in turn controlled via station
relay and displaced signal strength.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

open scoped BigOperators

variable {K : Type} [NormedField K] {N : ℕ} [NeZero N] [Scope] [Clock]

variable {phase : PhaseBase K} {s : Seq K}
  {T : ∀ [Tick], ℝ} {m : ∀ [Tick], Map}
  {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} {d : ∀ [Tick], Deck L a}


variable (c : Course T phase s N a m) (g : Enabled T phase s d)
  {k : ∀ [Tick], ℕ} (hk : Often (k < a.layers)) (i : ∀ [Tick], Fin N)
  {z : ∀ [Tick], L.F.board.Flag d.A}
  (hz : Steam (m.pod (N:=N) d (Map.turn k i.val)) z)

include c g hk hz

lemma gain (r : ∀ [Tick], Row) :
    dot (d.x (m.lo i r) k) ((L.atBand .low (m.lo i r)).flag z) -
      dot (d.x (m.lo i r) (k+1)) ((L.atBand .low (m.lo i r)).flag z) ≤
        ink (2 * share a / N) := by
  obtain ⟨θ,key⟩ := course_key c.keys hk
  have hp : Often (a.permits θ) := by pulse [key] with v; exact v.permits
  have l := c.lo i r
  have h := c.hi i r
  have f := signal c g hk i r key hz
  rw [ink_neg] at f
  rw [sub_le_comm, sub_eq_add_neg]
  refine le_trans (add_le_add le_rfl f) ?_
  have s := fleet c g (Map.turn k i.val) i r
  have hk' : Often (k ≤ a.layers) := by pulse [hk] with q; exact q.le
  refine s.capture (ready c.toTrack g (steps_turn hk)) hz
    (g.low l hk') (g.low l hk) (g.high h hp) ?_
  intro p q
  refine (g.crossing l h ?_ (s.ferry p q).area_pos hk' hp).2.2 ?_
  · pulse [q,c.station] with q v; exact v q
  · pulse [q,key] with q v; exact v.reads p q

lemma turn {z' : ∀ [Tick], L.F.board.Flag d.A}
    (hz' : Steam (m.pod (N:=N) d (Map.turn k (i.val+1))) z') :
    dot z z - dot z' z' ≤ ink (4 * share a / N / N) := by
  refine (le_add_of_nonneg_right (gap2_nonneg z z')).trans
    ((hz.varies hz' g.works (by pulse; rfl) (by pulse; rfl)).trans ?_)
  let u : ∀ [Tick], Fin N → Row → ℕ → ℝ := fun j r n =>
    pairing (d.x (m.lo j r) n) ((L.atBand .low (m.lo j r)).flag z)
  let f : ∀ [Tick], Fin N → Row → ℝ := fun j r =>
    u j r (Map.turn k i.val j) - u j r (Map.turn k (i.val+1) j)
  have v : glim ((m.pod (N:=N) d (Map.turn k i.val)).score z -
      (m.pod (N:=N) d (Map.turn k (i.val+1))).score z) =
      glim (𝔼 j, 𝔼 r, f j r) := by
    pulse
    simp only [Recipe.score,Map.pod,d.board,f,Finset.expect_sub_distrib]
    rfl
  rw [ink_congr v]
  have e : ink (𝔼 j, 𝔼 r, f j r) ≤ ink (2 * share a / N / N + 0) := by
    refine average (fun j => 𝔼 r, f j r) i _ _ (fun j => ⟨fun eq => ?_,fun ne => ?_⟩)
    · apply ink_avg_le
      intro r
      have g := gain c g hk i hz r
      rw [ink_add,ink_zero,add_zero]
      rw [dot,dot,← ink_sub] at g
      refine le_trans (ink_congr ?_).le g
      pulse [eq] with eq
      rw [← eq]
      simp [f,u,Map.turn]
    · apply ink_avg_le
      intro r; refine (ink_congr ?_).le
      pulse [ne] with ne
      have : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp only [f,Map.turn,this, sub_self]
  refine (mul_le_mul_of_nonneg_left e (by norm_num)).trans_eq ?_
  rw [← ink_two_mul]
  apply ink_congr
  pulse; ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
