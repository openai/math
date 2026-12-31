module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Turn
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Elevation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets

/-!
# Sweep obstruction gives weak center

Telescope through the rounds of exposing a layer at each low slot.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

section
variable [Scope] [Clock]

private lemma telescope (f : ∀ [Tick], ℕ → ℝ) (n : ∀ [Tick], ℕ) (t : ∀ [Tick], ℝ)
    (p : Often (0 < n)) (m : Moderate base (glim (fun [Tick] => (n:ℝ))))
    (h : ∀ i : ∀ [Tick], ℕ, Often (i < n) → ink (f i) - ink (f (i+1)) ≤ ink t) :
    ink (f 0) - ink (f n) ≤ ink (n * t) := by
  obtain ⟨i,q⟩ := Often.choose (show Often (∃ i ∈ Finset.range n,
      ∀ j ∈ Finset.range n, f j - f (j+1) ≤ f i - f (i+1)) from by
    pulse [p] with p
    exact Finset.exists_max_image _ (fun i => f i - f (i+1)) ⟨0,Finset.mem_range.mpr p⟩)
  have v := h i (by pulse [q] with q; exact Finset.mem_range.mp q.1)
  rw [← ink_sub] at v ⊢
  refine le_trans (ink_le ?_) (ink_mul_le_left v m (by pulse; positivity))
  pulse [q] with q
  simpa only [Finset.sum_range_sub',Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum q.2

private lemma asleep {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
    {r : ∀ [Tick], Recipe L A} {z : ∀ [Tick], L.F.board.Flag A}
    (w : Often L.Works) (a : Recipe.Ready r) (g : Steam r z)
    (h : ∀ i : ∀ [Tick], r.cell, Hazy (r.x i) 0) :
    dot z z ≤ 0 := by
  refine g.self.trans (ink_avg_le ?_)
  intro i
  simp only [Rack.run_refl]
  change dot (r.x i) ((r.restrict i.1).flag z) ≤ 0
  rw [(h i).gsubst_dot (((a.bench i.1).preserve w).tame g.tame),dot_comm,dot_zero]

variable {K : Type} [NormedField K] {N : ℕ} [NeZero N]
variable {phase : PhaseBase K} {s : Seq K}
  {T : ∀ [Tick], ℝ} {m : ∀ [Tick], Map}
  {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} {d : ∀ [Tick], Deck L a}

private lemma weak (c : Course T phase s N a m) (g : Enabled T phase s d)
    {bot : ∀ [Tick], Bot L} (h : Engine bot) :
    Dim T (N:=N) m.low d := by
  have num : 0 < N := NeZero.pos _
  let f : ∀ [Tick], (Fin N → ℕ) → ℝ := fun l =>
    pairing (bot (m.pod d l)) (bot (m.pod d l))
  have lap (k : ∀ [Tick], ℕ) (hk : Often (k < a.layers)) :
      ink (f (fun _ => k)) - ink (f (fun _ => k+1)) ≤ ink (4 * share a / N) := by
    have v (i : ∀ [Tick], Fin N) : ink (f (Map.turn k i.val)) -
        ink (f (Map.turn k (i.val+1))) ≤ ink (4 * share a / N / N) :=
      turn c g hk i (h.answers (ready c.toTrack g (steps_turn hk)))
        (h.answers (ready c.toTrack g (steps_turn hk)))
    have u := telescope (fun j => f (Map.turn k j)) N (4 * share a / N / N)
      (by pulse; exact num) (limited_std N).moderate (by
        intro j hj
        let i : ∀ [Tick], Fin N := ⟨j%N,Nat.mod_lt _ num⟩
        rw [← ink_sub]
        have vi := v i
        rw [← ink_sub] at vi
        refine le_trans (ink_congr ?_).le vi
        pulse [hj] with a
        rw [show i.val = j from Nat.mod_eq_of_lt a])
    have first (j : ℕ) : Map.turn (N:=N) j 0 = (fun _ => j) := by ext; simp [Map.turn]
    have last (j : ℕ) : Map.turn (N:=N) j N = (fun _ => j+1) := by ext; simp [Map.turn]
    simp only [first,last] at u
    refine u.trans_eq (ink_congr ?_)
    pulse; field_simp
  have q := telescope (fun j => f (fun _ => j)) a.layers (4 * share a / N)
    (by pulse [c.valid] with v; exact v.layers) c.layers lap
  have e : ink (f (fun _ => a.layers)) ≤ 0 := by
    have r := ready c.toTrack g (k := fun _ : Fin N => a.layers)
      (by unfold Steps; pulse; exact fun _ => le_rfl)
    exact asleep g.works r (h.answers r) (fun i =>
      g.clear (c.lo i.1.1.1 (i.1.1.2,i.1.2)))
  have u := ready c.toTrack g (k := fun _ : Fin N => 0)
    (by unfold Steps; pulse; exact fun _ => Nat.zero_le _)
  refine ⟨c.low,u,_,h.answers u,(le_sub_iff_add_le.mpr (add_le_of_nonpos_right e)).trans (q.trans_eq ?_)⟩
  rw [← ink_std]
  apply ink_congr
  pulse [c.valid] with v
  have := v.layers
  unfold share
  field_simp

end

public theorem obstruction_api (p : Pressure) : API where
  obstruction h g _ e := by
    obtain ⟨_,m,c,u,v⟩ := elevate h g e
    refine ⟨inferInstance,m.low,c.layers,u,v,?_⟩
    intro L dck en
    obtain ⟨_,b⟩ := p L en.works
    exact weak c en b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
