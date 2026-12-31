module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Wave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Cross estimates for linked layouts

A response from one layout is free as a test of the other.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse
open scoped BigOperators

variable [Scope] [Clock] {A B C : ∀ [Tick], Alphabet}

lemma Fits.run {R : ∀ [Tick], Rack} {x : ∀ [Tick], R.Flag A}
    (p : ∀ [Tick], Port A B) (hx : Fits x) : Fits (R.run p x) := by
  simp only [Fits] at *
  pulse [hx] with h
  exact Rack.run_inRange _ _ h

variable {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b c : ∀ [Tick], Band}

lemma Cheap.run {x : ∀ [Tick], (L.slot s b).Flag A} (p : ∀ [Tick], Port A B)
    (hx : Cheap x) : Cheap ((L.slot s b).run p x) := by
  obtain ⟨y,hxy,f,h⟩ := hx.serves
  refine ⟨hx.tame.run p, _, hxy.run p, f.run p, ?_⟩
  simp only [Fee.toll_run]; exact h

lemma fuel_cap : Moderate fuel (glim cap) :=
  glim_cap.symm ▸ credit.subpower.moderate

lemma base_fuel : Moderate fuel base :=
  credit.subpower.moderate.trans between.subpower.moderate

/-- A steam response can be tested on the other side when the
crest of its recipe is small compared to the new mass. -/
lemma Steam.free {r : ∀ [Tick], Recipe L A} {z : ∀ [Tick], L.F.board.Flag A}
    (hz : Steam r z) (hw : Often L.Works)
    (p : ∀ [Tick], Port A C) (mass : ∀ [Tick], ℝ)
    (hm : Often (0 < mass))
    (hn : Negligible fuel (glim (r.crest / mass))) :
    Free mass (L.F.cost r.side.flip) (L.F.board.run p z) := by
  obtain ⟨R,hR,hr⟩ := hz.cross
  refine ⟨_, Hazy.refl _, hz.fits.run p, (cap * R) * (r.crest / mass), ink_eq_zero.mpr ?_,?_⟩
  · rw [glim_mul,glim_mul]
    exact base_fuel.of_negligible ((fuel_cap.mul hR).mul_negligible hn)
  · pulse [hm,hr,hw] with m h w
    rw [Fee.toll_run,Fee.toll,w.sound.cost_total,mul_zero,EReal.coe_zero, add_zero]
    have cp : 0 < cap := one_pos.trans_le cap_ge
    refine h.trans ?_
    rw [show cap * R * (r.crest / mass) * mass / cap = R * r.crest by field_simp]

section

variable {σ τ : ∀ [Tick], Type} [∀ [Tick], Fintype σ] [∀ [Tick], Nonempty σ]
variable [∀ [Tick], Fintype τ] [∀ [Tick], Nonempty τ]
variable {x : ∀ [Tick] (u : Band), σ → (L.slot s u).Flag A}
variable {z : ∀ [Tick], L.F.board.Flag A}
variable (y : ∀ [Tick] (u : Band), τ → (L.slot s.flip u).Flag B)

lemma Linked.free (hz : Steam (b.layout L s σ x) z)
    (hw : Often L.Works) (hb : Journey L s b) (hc : Journey L s.flip c)
    (h : Linked L s b c) (p : ∀ [Tick], Port A C) :
    Free (c.layout L s.flip τ y).mass (L.F.cost s.flip) (L.F.board.run p z) := by
  apply hz.free hw
  · pulse [hc.good] with g
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) g.mp
  obtain ⟨i,hi⟩ := often_max fun i : Row => (b.cell i).other s
  have hp := h.fastRow hb hc.good hc.toBench (by pulse; exact .refl _) i
  refine hp.left.mono (leO_of_abs_le ?_)
  pulse [hi,hc.good,(hb.row i).good] with hi hc hg
  let r := b.layout L s σ x
  let t := c.layout L s.flip τ y
  have he : r.crest = (b.cell i).other s :=
    le_antisymm (Finset.sup'_le _ _ (fun j _ => hi j))
      (Finset.le_sup' (fun j => (b.cell j).other s) (Finset.mem_univ i))
  have ht : c.m ≤ t.mass :=
    le_mul_of_one_le_left hc.mp.le (Nat.one_le_cast.mpr Fintype.card_pos)
  change |r.crest / t.mass| ≤ _
  rw [he,abs_of_pos (div_pos (hg.other_pos _) (hc.mp.trans_le ht))]
  exact (div_le_div_of_nonneg_left (hg.other_pos _).le hc.mp ht).trans (le_abs_self _)

variable {y}
variable {w : ∀ [Tick], L.F.board.Flag B}

/-- Crossing lower bound at responses from a pointwise threshold on all
shots, excepting rare primes as in `Fires`. -/
lemma Linked.crossing
    (h : Linked L s b c)
    (hw : Often L.Works) (hb : Journey L s b) (hc : Journey L s.flip c)
    (hz : Steam (b.layout L s σ x) z) (hw' : Steam (c.layout L s.flip τ y) w)
    (ready : Recipe.Ready (c.layout L s.flip τ y))
    (p : ∀ [Tick], Port A C) (q : ∀ [Tick], Port B C)
    (t : ∀ [Tick], ℝ)
    (test : ∀ (j : ∀ [Tick], σ) (i : ∀ [Tick], Row) (k : ∀ [Tick], τ),
      Fires b c (fun i => (L.slot s (b.cell i)).run p (x _ j))
        ((L.slot s.flip (c.cell i)).run q (y _ k)) t) :
    ink t ≤ dot (L.F.board.run p z) (L.F.board.run q w) := by
  have hx := hw'.test q _ (hz.tame.run p) (h.free y hz hw hb hc p)
  rw [dot_comm]
  refine le_trans ?_ hx
  unfold Recipe.board
  apply le_ink_avg
  intro i
  rw [← dot,dot_comm]
  exact hz.wave hw h hb hc.good (hc.row i.1) (hc.within i.1) p
    ((ready.cheap i).run q) t (fun j => test j _ i.2)

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
