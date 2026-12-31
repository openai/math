module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Workshop.SlabMove

/-!
# Counter price cubes from a workshop
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

namespace Orchard.Workshop
open Cube Prices
variable {σ : Type} {O : Orchard σ} {W : Workshop O}

/-- Square of disjoint relaxations. Shape kept vertex-wise for easier
application. -/
structure Square (W : Workshop O) (z : Vtx 2 → σ → ℝ)
    (a : Vtx 2 → O.Fee) (d : Fin 2 → O.Fee) : Prop where
  live : ∀ s, O.Live (z s) (a s)
  edge {s t j} : Cube.Step s t j → z s = z t ∧ a t + d j = a s
  gate : ∀ j, W.gate (d j)
  apart : ∀ x, ∃ j, d j x = 0

namespace Square
variable {z a d} (r : Square W z a d) (w : W.Ready)

/- One-axis rebate in a square. -/
include w in
private lemma apply_one {d' : O.Fee} (g : W.gate d') {c} (gc : W.gate (bead O c))
    {z : Vtx 2 → σ → ℝ} {f : Vtx 2 → O.Fee}
    (weak : ∀ s, O.weak (z s) (f s)) (j : Fin 2)
    (step : ∀ s t, Cube.Step s t j → z s = z t ∧ f t + d' = f s)
    (s : Vtx 2) :
    O.weak (z s) (f s + (if s j then clip d' c else 0)) := by
  split
  · rename_i h
    let t : Vtx 2 := fun k => if k = j then false else s k
    obtain ⟨eq, eq'⟩ := step t s ⟨by simp [t], h, fun k ne => ite_eq_right ne⟩
    refine w.rebate g gc (weak s) ?_
    rw [← eq, eq']
    exact weak t
  · simpa using weak s

include r w

private lemma weak {c} (gc : W.gate (bead O c)) (s : Vtx 2) :
    O.weak (z s) (a s + load s (fun j => clip (d j) c)) := by
  rw [load, Fin.sum_univ_two, ← add_assoc]
  have weak := apply_one w (r.gate 0) gc (fun s => (r.live s).weak) 0
    (fun _ _ => r.edge)
  refine apply_one w (r.gate 1) gc weak 1 ?_ s
  intro s t h
  refine ⟨(r.edge h).1, ?_⟩
  rw [add_right_comm, (r.edge h).2, h.same 0 (by decide)]

lemma win {H} (hH : 0 < H) :
    (tile O.native ⊤ ⊤ H 0 z a (fun _ => none)).Pairable := by
  refine pairable W _ _ _ _ _ _ _ _ w hH (by decide)
    (fun _ _ => r.live _) (fun s _ => w.bounded
      (w.toSound.shift_mem (r.live s).mem _)) ?_ ?_
  · intro s t j h _
    refine ⟨(r.edge h).1, ?_⟩
    rw [← (r.edge h).2]
    exact le_add_of_nonneg_right (w.gate_nonneg (r.gate j))
  intro ε hε
  obtain ⟨c, gc, cp, cs⟩ := w.small (half_pos hε)
  let f j := clip (d j) c
  let b s := a s + load s f
  refine ⟨⟨b, (fun _ => none), fun j => gap (d j) c,
    (fun j => w.gap_gate (r.gate j) gc), ?_, (fun _ => trivial), ?_,
    (fun s _ => weak r w gc s), ?_⟩⟩
  · intro x
    obtain ⟨j, hj⟩ := r.apart x
    exact ⟨j, gap_pos.mpr (hj.trans_lt cp)⟩
  · intro s _
    constructor
    · apply le_add_of_nonneg_right
      simpa using load_mono (fun j =>
        clip_nonneg (w.gate_nonneg (r.gate j)) cp.le) s
    · have ff j : f j ≤ 0 + bead O c := by
        rw [zero_add]; exact clip_small _ _
      have small := load_bound (fun _ => cp.le) ff s
      rw [smul_zero, zero_add, two_smul] at small
      refine (add_le_add le_rfl small).trans ?_
      exact fun _ => add_le_add le_rfl ((add_le_add cs cs).trans (add_halves ε).le)
  · intro s t j h _
    have e : b t - b s = f j - d j := by
      unfold b
      rw [load_step h, ← (r.edge h).2]
      abel
    rw [(r.edge h).1, sub_self, e]
    refine ⟨⟨rfl, sub_nonpos.mp ?_⟩, w.gap_quiet (r.gate j) gc, ?_⟩
    · rw [e]
      exact sub_nonpos.mpr (clip_le _ _)
    intro _ x hx
    symm
    rw [← sub_eq_zero]
    exact (congrFun e x).trans (sub_eq_zero.mpr (clip_eq hx))

end Square

open AG Lab Wall
variable {R : Roster} {S : Shape R} {τ : Type} {Q : Counter S τ}

def cash (p : O.Prices Q) (d : Q.E) := p.read (Q.costs.eCost d)

variable [Finite τ]

structure Sanction (W : Workshop O) (p : O.Prices Q) : Prop extends p.Good where
  gate : ∀ d, W.gate (cash p d)
  rich : ∀ d t, Q.H t ∈ Q.M.special.gd.positive →
    W.rich (cash p d) (p.width t) (p.fee t)
  shelter : ∀ {d z}, Roof Q d z →
    ∀ᶠ u in 𝓝 (0 : ℝ), W.shade (cash p d) (p.width z) (p.fee z - u • cash p d)
  apart : ∀ d e, Q.desk.apart d e → ∀ x,
    cash p d x = 0 ∨ cash p e x = 0

variable {p : O.Prices Q}

private lemma widthLayer (p : O.Prices Q) (z d t b k) :
    p.width (slabLayer Q z d t b k) = p.width z + k • p.width t := by
  rw [width_eq, width_slabLayer, map_add, map_nsmul]
  rfl

private lemma slabDeck (p : O.Prices Q) (t n z d inc) :
    p.slab t n z d inc =
    deck (p.width z)
      (fun b => p.fee (z + (if b then relief Q d else 0))) (p.note inc) n t := by
  unfold slab deck tile
  congr 1
  · funext s
    exact widthLayer ..
  · funext s
    rw [slabLabel, slabLayer, map_add, map_nsmul]
    rfl

theorem tiler (w : W.Ready) (g : W.Sanction p) :
    p.Tiler where
  toGood := g.toGood
  slab_pairable {t n z d inc} h dn safe fi hi floors := by
    rw [slabDeck]
    refine Rungs.win (d := cash p d)
      ⟨g.toGood.live fi, dn, g.gate _, ?_, g.rich _ _ hi, ?_, ?_⟩ w h
    · simp [fee_neg, cash]
    · intro b
      cases b
      · simpa using g.shelter safe.1
      · simpa [width_zero] using g.shelter safe.2
    · intro b k lo up
      have live := g.toGood.live (floors b k lo up)
      rw [widthLayer, slabLayer, map_add, map_nsmul] at live
      exact live
  apart_pairable {t z d} h ap floors := by
    let lab := apartLabel Q z d
    refine Square.win (d := fun j => cash p (d j))
      (z := fun s => p.width (lab s)) (a := fun s => p.fee (lab s))
      ⟨fun s => g.toGood.live (floors s), ?_, fun _ => g.gate _, ?_⟩ w h
    · intro s u j h
      simp [lab, apartLabel_step Q z d h, width_zero, fee_neg, cash]
    · intro x
      exact (g.apart _ _ ap x).elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)

end Orchard.Workshop
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
